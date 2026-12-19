module

public import PhyloAstral.Placement
public import Phylogenetics.Tree.AstralDP
public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Metric
public import Phylogenetics.Hierarchy.Counts

/-!
# The dynamic program over rooted nodes, and Theorem 3 of wASTRAL

wASTRAL (Zhang, Mirarab 2022) searches for a species tree by placing the species one by one, each
at a place of largest score (Supplementary Algorithm S1, `Place`), and by a final dynamic program
over the nodes of the trees of several such rounds (Supplementary Algorithm S2, `OptimalTreeDP`).
Both steps run ASTRAL's recursion with the splits of a cluster constrained by rooted nodes: a node
`(C, A)`, the cluster `C` with its child `A`, stands for the tripartition `A | C \ A | Cᶜ`.
ASTRAL-Pro 2, ASTER and the other methods built on this search share the program and its
correctness, here for any quartet weights `w : QuartetTree X → ℝ`.

* `rootedNodes`, `IsNodeTree`, `nodeSplits`, `nodeValue`, `nodeOptimalSplits`, `nodeTrace`: the
  nodes of a rooted tree, the binary trees with nodes in a set `𝒩`, and the recursion over the
  allowed nodes with its backtracking (`OptimalTreeDP`);
* `Tripartition`: a tripartition of the species, as the triple of its parts, which indexes the
  tables of `Place`;
* `placementNodes`, `placeBest`: the nodes of the placements of a species, and the output of
  `Place`, the dynamic program over them;
* `finalNodes`, `finalTree`, `NodesIn`: the final dynamic program over the nodes of the greedy
  trees, each rooted at the pendant edge of one taxon `x₀`, and the property of its output that
  each internal node (a `Phylogenetics.IsVertexPartition`) is an internal node of a greedy tree;
* `Theorem3`, `DynamicProgram`: the statements of Theorem 3 (the placement is optimal) and of the
  correctness of the final dynamic program ("The DP step computes an optimal species tree restricted
  to the tripartitions of `W*`");
* `nodeTrace_spec`: the recursion returns a tree over the allowed nodes of largest weight;
* `isNodeTree_placementNodes_iff`: the trees whose nodes are nodes of placements are the
  placements;
* `theorem3`, `dynamicProgram`: the two statements, proved.

Theorem 3 here is the half of wASTRAL's Theorem 3 that does not depend on the weights: wASTRAL
computes the weights of the tripartitions from the gene trees with counters (its Figure 6, Table S1
and Propositions 5 to 7), and the program here reads exact weights. The proof that the trees over
the nodes of the placements are the placements goes through the tripartitions that `Place` records
(`placeEntries`, private here).

## Sources

From lean4-wastral (`Wastral/Algorithm/AstralPro2Bridge.lean`, in the namespace
`Wastral.AstralPro2`; the tables and the search space of `Place` from
`Wastral/Algorithm/Place.lean`, `Wastral/Algorithm/DP.lean` and `Wastral/Algorithm/Counters.lean`),
where these statements are those of lean4-astral-pro2
(`AstralPro2/External/ZhangMirarab2022/Defs.lean`), which ASTRAL-Pro 2's claims use.
<https://github.com/formal-phylogenetics>.

## References

* C. Zhang, S. Mirarab, *Weighting by gene tree uncertainty improves accuracy of quartet-based
  species trees*, Mol. Biol. Evol. 39 (2022), msac215, "Optimization Algorithm", Theorem 3 and
  Supplementary Algorithms S1 and S2.
* C. Zhang, S. Mirarab, *ASTRAL-Pro 2: ultrafast species tree reconstruction from multi-copy gene
  family trees*, Bioinformatics 38 (2022) 4949–4950.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace PhyloAstral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The recursion over allowed nodes -/

/-- The nodes of a rooted tree `R`, given by its clusters: the pairs `(U, A)` of a cluster `U` and
one of its children `A`. A binary node appears twice, once with each child. -/
def rootedNodes (R : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  R.biUnion fun U => (childClusters R U).image fun A => (U, A)

/-- `R` is a binary rooted tree on the taxa `C`, given by its clusters, whose nodes all lie in the
set of nodes `𝒩`. -/
inductive IsNodeTree (𝒩 : Finset (Finset X × Finset X)) : Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsNodeTree 𝒩 {x} {{x}}
  | node {A B : Finset X} {RA RB : Finset (Finset X)} (hA : (A ∪ B, A) ∈ 𝒩) (hB : (A ∪ B, B) ∈ 𝒩)
      (hAB : Disjoint A B) (hRA : IsNodeTree 𝒩 A RA) (hRB : IsNodeTree 𝒩 B RB) :
      IsNodeTree 𝒩 (A ∪ B) (insert (A ∪ B) (RA ∪ RB))

/-- The allowed splits of `C`: the nonempty `A ⊂ C` such that `(C, A)` and `(C, C \ A)` are nodes of
`𝒩`. -/
def nodeSplits (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) : Finset (Finset X) :=
  (univ : Finset (Finset X)).filter fun A => A.Nonempty ∧ A ⊂ C ∧ (C, A) ∈ 𝒩 ∧ (C, C \ A) ∈ 𝒩

theorem card_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : A.card < C.card :=
  card_lt_card (mem_filter.1 h).2.2.1

theorem card_sdiff_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : (C \ A).card < C.card := by
  obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
  exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The recursion of `OptimalTreeDP` (Supplementary Algorithm S2), that of ASTRAL over the allowed
nodes: `V(C) = max {V(A) + V(C \ A) + W(A|C \ A|Cᶜ)}` over the allowed splits of `C`, with
`V({x}) = 0`. The value `⊥` means that `C` has no binary tree with nodes in `𝒩`. -/
def nodeValue (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    WithBot ℝ :=
  if C.card = 1 then 0 else
    (nodeSplits 𝒩 C).attach.sup fun A =>
      nodeValue w 𝒩 A.1 + nodeValue w 𝒩 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_nodeSplits A.2
  · exact card_sdiff_lt_of_mem_nodeSplits A.2

/-- The allowed splits of `C` attaining the maximum in the recursion. -/
def nodeOptimalSplits (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    (C : Finset X) : Finset (Finset X) :=
  (nodeSplits 𝒩 C).filter fun A =>
    nodeValue w 𝒩 C = nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking (`DPTree` of Supplementary Algorithm S2), with an arbitrary choice among the
optimal splits. On a `C` of value `⊥` the result means nothing. -/
def nodeTrace (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    Finset (Finset X) :=
  if h : (nodeOptimalSplits w 𝒩 C).Nonempty then
    insert C (nodeTrace w 𝒩 h.choose ∪ nodeTrace w 𝒩 (C \ h.choose))
  else {C}
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1
  · exact card_sdiff_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1

/-! ### Placement (Supplementary Algorithm S1) -/

/-- The nodes of all the placements of `i` on `R`: the tripartitions whose weights `Place`
computes. -/
def placementNodes (R : Finset (Finset X)) (i : X) : Finset (Finset X × Finset X) :=
  (placements R i).biUnion rootedNodes

/-- The output `O` of `Place` (Supplementary Algorithm S1): the dynamic program over the nodes of
all placements of `i` on the tree `R` on the species `C`, for the weights `w` restricted to the
quartets on `insert i C`. -/
def placeBest (w : QuartetTree X → ℝ) (R : Finset (Finset X)) (C : Finset X) (i : X) :
    Finset (Finset X) :=
  nodeTrace (restrictWeight (insert i C) w) (placementNodes R i) (insert i C)

/-- The statement of **Theorem 3** (`wastral:thm:3`) of Zhang, Mirarab 2022, for any quartet
weights: for a binary rooted tree `R` on the species `C` and a species `i ∉ C`, the output of
`Place` is one of the placements of `i` on `R`, and its score, for the weights restricted to
`insert i C`, is the largest among the placements. -/
def Theorem3 (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) (R : Finset (Finset X))
    (i : X), IsBinaryClusterTree 𝒞 C R → i ∉ C →
      placeBest w R C i ∈ placements R i ∧
        ∀ P ∈ placements R i, quartetSupport (restrictWeight (insert i C) w) P ≤
          quartetSupport (restrictWeight (insert i C) w) (placeBest w R C i)

/-! ### The final dynamic program (Supplementary Algorithm S2) -/

/-- The search space of the final step: the nodes of the greedy trees `T j`, each rooted at the
pendant edge of the taxon `x₀`. -/
def finalNodes (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) : Finset (Finset X × Finset X) :=
  univ.biUnion fun j => rootedNodes (rootedAt (T j) x₀)

/-- The output of the final step: the unrooted tree of the tree that the dynamic program over the
nodes of the greedy trees returns. -/
def finalTree (w : QuartetTree X → ℝ) (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    Finset (Finset X) :=
  unroot (nodeTrace w (finalNodes x₀ T) univ)

/-- Each internal node of `T'` is an internal node of one of the trees `T j`. -/
def NodesIn {r : ℕ} (T : Fin r → Finset (Finset X)) (T' : Finset (Finset X)) : Prop :=
  ∀ P, IsVertexPartition T' P → ∃ j, IsVertexPartition (T j) P

/-- The statement of the correctness of the final dynamic program (`wastral:dp`; Zhang, Mirarab
2022, "Dynamic Programming": "The DP step computes an optimal species tree restricted to the
tripartitions of `W*`"), for any quartet weights: for at least one greedy tree, all binary, the
output is a binary tree, each of its internal nodes is an internal node of a greedy tree, and no
binary tree with that property has a larger quartet score. -/
def DynamicProgram (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (x₀ : X) (r : ℕ) (T : Fin r → Finset (Finset X)), 0 < r →
    (∀ j, IsBinaryTree (T j)) →
      IsBinaryTree (finalTree w x₀ T) ∧ NodesIn T (finalTree w x₀ T) ∧
        ∀ T', IsBinaryTree T' → NodesIn T T' →
          quartetSupport w T' ≤ quartetSupport w (finalTree w x₀ T)

/-! ### Clusters of binary trees -/

/-- A binary cluster tree with clusters in `𝒞` is one with clusters anywhere. -/
private theorem isBinaryClusterTree_univ {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)}
    (h : IsBinaryClusterTree 𝒞 C R) : IsBinaryClusterTree univ C R := by
  induction h with
  | leaf x => exact .leaf x
  | node _ _ hAB _ _ ihA ihB => exact .node (mem_univ _) (mem_univ _) hAB ihA ihB

omit [Fintype X] in
/-- In a laminar family of nonempty sets, a set strictly inside the union of two disjoint members
lies inside one of them. -/
private theorem subset_or_subset_of_ssubset_union {R : Finset (Finset X)}
    (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) {B C E : Finset X} (hB : B ∈ R)
    (hC : C ∈ R) (hE : E ∈ R) (hBC : Disjoint B C) (hEBC : E ⊂ B ∪ C) : E ⊆ B ∨ E ⊆ C := by
  by_cases hEC : Disjoint E C
  · left
    intro y hy
    exact (mem_union.1 (hEBC.subset hy)).resolve_right (disjoint_left.1 hEC hy)
  by_cases hEB : Disjoint E B
  · right
    intro y hy
    exact (mem_union.1 (hEBC.subset hy)).resolve_left (disjoint_left.1 hEB hy)
  exfalso
  obtain ⟨y, hyE, hyB⟩ := not_disjoint_iff.1 hEB
  obtain ⟨z, hzE, hzC⟩ := not_disjoint_iff.1 hEC
  have hBE : B ⊆ E := by
    rcases hlam E hE B hB with h | h | h
    · exact absurd (h hzE) (disjoint_right.1 hBC hzC)
    · exact h
    · exact absurd hyB (disjoint_left.1 h hyE)
  have hCE : C ⊆ E := by
    rcases hlam E hE C hC with h | h | h
    · exact absurd (h hyE) (disjoint_left.1 hBC hyB)
    · exact h
    · exact absurd hzC (disjoint_left.1 h hzE)
  exact not_subset_of_ssubset hEBC (union_subset hBE hCE)

/-- In a laminar family of nonempty sets, two disjoint members are the children of their union. -/
private theorem childClusters_eq_pair_of_laminar {R : Finset (Finset X)}
    (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) (hne : ∀ U ∈ R, U.Nonempty)
    {B C : Finset X} (hB : B ∈ R) (hC : C ∈ R) (hBC : Disjoint B C) :
    childClusters R (B ∪ C) = {B, C} :=
  childClusters_eq_pair hlam hB hC hBC (hne B hB) (hne C hC)

/-- A singleton has no children in a family of nonempty sets. -/
private theorem childClusters_singleton_eq_empty {R : Finset (Finset X)} (hne : ∀ U ∈ R, U.Nonempty)
    (x : X) : childClusters R {x} = ∅ := by
  ext V
  simp only [mem_childClusters, notMem_empty, iff_false, not_and]
  intro hV hVx
  obtain ⟨y, hy⟩ := hne V hV
  have := hVx.subset hy
  rw [mem_singleton] at this
  subst this
  exact absurd (singleton_subset_iff.2 hy) (not_subset_of_ssubset hVx)

omit [Fintype X] in
/-- Every cluster of a binary cluster tree with at least two taxa is the union of two disjoint
clusters of the tree. -/
private theorem IsBinaryClusterTree.exists_split {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) :
    ∀ U ∈ R, 2 ≤ U.card → ∃ B ∈ R, ∃ D ∈ R, Disjoint B D ∧ B ∪ D = U := by
  induction h with
  | leaf x =>
    intro U hU hc
    rw [mem_singleton] at hU
    rw [hU, card_singleton] at hc
    omega
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    intro U hU hc
    rcases mem_insert.1 hU with rfl | hU
    · exact ⟨A, mem_insert_of_mem (mem_union_left _ hRA.self_mem), B,
        mem_insert_of_mem (mem_union_right _ hRB.self_mem), hAB, rfl⟩
    · rcases mem_union.1 hU with hU | hU
      · obtain ⟨B', hB', D', hD', h⟩ := ihA U hU hc
        exact ⟨B', mem_insert_of_mem (mem_union_left _ hB'), D',
          mem_insert_of_mem (mem_union_left _ hD'), h⟩
      · obtain ⟨B', hB', D', hD', h⟩ := ihB U hU hc
        exact ⟨B', mem_insert_of_mem (mem_union_right _ hB'), D',
          mem_insert_of_mem (mem_union_right _ hD'), h⟩

/-- The children of a cluster of a binary cluster tree are the same in every laminar family of
nonempty sets that contains the tree. -/
private theorem IsBinaryClusterTree.childClusters_eq_of_subset {𝒞 : Finset (Finset X)}
    {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) {R' : Finset (Finset X)}
    (hRR' : R ⊆ R') (hlam : ∀ U ∈ R', ∀ V ∈ R', U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    (hne : ∀ U ∈ R', U.Nonempty) {U : Finset X} (hU : U ∈ R) :
    childClusters R' U = childClusters R U := by
  by_cases hc : 2 ≤ U.card
  · obtain ⟨B, hB, D, hD, hBD, rfl⟩ := IsBinaryClusterTree.exists_split h U hU hc
    rw [childClusters_eq_pair_of_laminar hlam hne (hRR' hB) (hRR' hD) hBD,
      childClusters_eq_pair_of_laminar h.laminar h.nonempty hB hD hBD]
  · have h1 : U.card = 1 := by
      have := card_pos.2 (h.nonempty U hU)
      omega
    obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    rw [childClusters_singleton_eq_empty hne, childClusters_singleton_eq_empty h.nonempty]

/-! ### Trees over allowed nodes -/

/-- The nodes of a tree are its clusters with one of their children. -/
theorem mem_rootedNodes {R : Finset (Finset X)} {U A : Finset X} :
    (U, A) ∈ rootedNodes R ↔ U ∈ R ∧ A ∈ childClusters R U := by
  unfold rootedNodes
  simp only [mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨U', hU', A', hA', rfl, rfl⟩
    exact ⟨hU', hA'⟩
  · rintro ⟨hU, hA⟩
    exact ⟨U, hU, A, hA, rfl, rfl⟩

/-- A tree over allowed nodes is a binary tree on its taxa. -/
theorem IsNodeTree.isBinaryClusterTree {𝒩 : Finset (Finset X × Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) : IsBinaryClusterTree univ C R := by
  induction h with
  | leaf x => exact .leaf x
  | node _ _ hAB _ _ ihA ihB => exact .node (mem_univ _) (mem_univ _) hAB ihA ihB

omit [Fintype X] in
/-- Trees over allowed nodes are trees over any larger set of nodes. -/
theorem IsNodeTree.mono {𝒩 𝒩' : Finset (Finset X × Finset X)} (h𝒩 : 𝒩 ⊆ 𝒩') {C : Finset X}
    {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) : IsNodeTree 𝒩' C R := by
  induction h with
  | leaf x => exact .leaf x
  | node hA hB hAB _ _ ihA ihB => exact .node (h𝒩 hA) (h𝒩 hB) hAB ihA ihB

/-- The nodes of a tree over allowed nodes are allowed. -/
theorem IsNodeTree.mem_of_mem_childClusters {𝒩 : Finset (Finset X × Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) :
    ∀ U ∈ R, ∀ A ∈ childClusters R U, (U, A) ∈ 𝒩 := by
  induction h with
  | leaf x =>
    intro U hU A hA
    rw [mem_singleton] at hU
    rw [hU, childClusters_singleton_eq_empty (fun V hV => by
      rw [mem_singleton] at hV; rw [hV]; exact singleton_nonempty x)] at hA
    simp at hA
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    intro U hU A' hA'
    have hQ := (IsNodeTree.node hA hB hAB hRA hRB).isBinaryClusterTree
    have hQA := hRA.isBinaryClusterTree
    have hQB := hRB.isBinaryClusterTree
    have hsubA : RA ⊆ insert (A ∪ B) (RA ∪ RB) :=
      fun V hV => mem_insert_of_mem (mem_union_left _ hV)
    have hsubB : RB ⊆ insert (A ∪ B) (RA ∪ RB) :=
      fun V hV => mem_insert_of_mem (mem_union_right _ hV)
    rcases mem_insert.1 hU with rfl | hU
    · rw [childClusters_eq_pair_of_laminar hQ.laminar hQ.nonempty (hsubA hQA.self_mem)
        (hsubB hQB.self_mem) hAB, mem_insert, mem_singleton] at hA'
      rcases hA' with rfl | rfl
      · exact hA
      · exact hB
    · rcases mem_union.1 hU with hU | hU
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQA hsubA hQ.laminar hQ.nonempty hU]
          at hA'
        exact ihA U hU A' hA'
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQB hsubB hQ.laminar hQ.nonempty hU]
          at hA'
        exact ihB U hU A' hA'

/-- A binary tree is a tree over its own nodes. -/
theorem IsBinaryClusterTree.isNodeTree_rootedNodes {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) : IsNodeTree (rootedNodes R) C R := by
  have key : ∀ {R' : Finset (Finset X)}, R ⊆ R' →
      (∀ U ∈ R', ∀ V ∈ R', U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) → (∀ U ∈ R', U.Nonempty) →
      IsNodeTree (rootedNodes R') C R := by
    induction h with
    | leaf x => exact fun _ _ _ => .leaf x
    | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
      intro R' hsub hlam hne
      have hsubA : RA ⊆ R' := fun V hV => hsub (mem_insert_of_mem (mem_union_left _ hV))
      have hsubB : RB ⊆ R' := fun V hV => hsub (mem_insert_of_mem (mem_union_right _ hV))
      have hch := childClusters_eq_pair_of_laminar hlam hne (hsubA hRA.self_mem)
        (hsubB hRB.self_mem) hAB
      have hAB' : A ∪ B ∈ R' := hsub (mem_insert_self _ _)
      exact .node (mem_rootedNodes.2 ⟨hAB', by rw [hch]; simp⟩)
        (mem_rootedNodes.2 ⟨hAB', by rw [hch]; simp⟩) hAB (ihA hsubA hlam hne)
        (ihB hsubB hlam hne)
  exact key Subset.rfl h.laminar h.nonempty

/-- The value of a singleton is `0`. -/
theorem nodeValue_of_card_eq_one (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    {C : Finset X} (h : C.card = 1) : nodeValue w 𝒩 C = 0 := by
  rw [nodeValue, ite_eq_left h]

/-- The value of `C` with `|C| ≠ 1`, as a supremum over the allowed splits. -/
theorem nodeValue_of_card_ne_one (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    {C : Finset X} (h : C.card ≠ 1) :
    nodeValue w 𝒩 C = (nodeSplits 𝒩 C).sup fun A =>
      nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
        ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ) := by
  rw [nodeValue, ite_eq_right h]
  exact sup_attach (nodeSplits 𝒩 C) fun A =>
    nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- The weight of a tree over allowed nodes is at most the value of the recursion. -/
theorem IsNodeTree.coe_treeWeight_le (w : QuartetTree X → ℝ) {𝒩 : Finset (Finset X × Finset X)}
    {C : Finset X} {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) :
    ((treeWeight w R : ℝ) : WithBot ℝ) ≤ nodeValue w 𝒩 C := by
  induction h with
  | leaf x =>
    rw [IsBinaryClusterTree.treeWeight_leaf, nodeValue_of_card_eq_one w 𝒩 (card_singleton x)]
    exact le_rfl
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    have hAne := hRA.isBinaryClusterTree.nonempty A hRA.isBinaryClusterTree.self_mem
    have hBne := hRB.isBinaryClusterTree.nonempty B hRB.isBinaryClusterTree.self_mem
    have hcard : (A ∪ B).card ≠ 1 := by
      rw [card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hAT : A ⊂ A ∪ B := by
      obtain ⟨x, hx⟩ := hBne
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hmem : A ∈ nodeSplits 𝒩 (A ∪ B) :=
      mem_filter.2 ⟨mem_univ _, hAne, hAT, hA, by rwa [hsd]⟩
    rw [IsBinaryClusterTree.treeWeight_node w hRA.isBinaryClusterTree hRB.isBinaryClusterTree hAB,
      nodeValue_of_card_ne_one w 𝒩 hcard]
    refine le_trans ?_ (le_sup hmem)
    simp only [hsd]
    rw [WithBot.coe_add, WithBot.coe_add]
    exact add_le_add (add_le_add ihA ihB) le_rfl

/-- Backtracking from a feasible `C` gives a tree over allowed nodes whose weight is the value of
the recursion. -/
theorem nodeTrace_spec_of_ne_bot (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    {C : Finset X} (hC : nodeValue w 𝒩 C ≠ ⊥) :
    IsNodeTree 𝒩 C (nodeTrace w 𝒩 C) ∧
      nodeValue w 𝒩 C = ((treeWeight w (nodeTrace w 𝒩 C) : ℝ) : WithBot ℝ) := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : C.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
      have hemp : ¬ (nodeOptimalSplits w 𝒩 {x}).Nonempty := by
        rintro ⟨A, hA⟩
        obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 (mem_filter.1 hA).1
        have h1' := card_lt_card hAC
        have h2' := card_pos.2 hne
        rw [card_singleton] at h1'
        omega
      rw [nodeTrace, dite_eq_right hemp, nodeValue_of_card_eq_one w 𝒩 (card_singleton x),
        IsBinaryClusterTree.treeWeight_leaf]
      exact ⟨.leaf x, rfl⟩
    · have hsup := nodeValue_of_card_ne_one w 𝒩 h1
      have hne : (nodeSplits 𝒩 C).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        rw [he, sup_empty] at hsup
        exact hC hsup
      obtain ⟨A₀, hA₀, hval₀⟩ := exists_mem_eq_sup (nodeSplits 𝒩 C) hne fun A =>
        nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
          ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)
      have hopt : (nodeOptimalSplits w 𝒩 C).Nonempty :=
        ⟨A₀, mem_filter.2 ⟨hA₀, hsup.trans hval₀⟩⟩
      rw [nodeTrace, dite_eq_left hopt]
      have hA := hopt.choose_spec
      generalize hopt.choose = A at hA
      obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
      obtain ⟨-, -, hAC, hCA, hCCA⟩ := mem_filter.1 hsplit
      rw [hval] at hC
      have hbot : nodeValue w 𝒩 A ≠ ⊥ ∧ nodeValue w 𝒩 (C \ A) ≠ ⊥ := by
        constructor
        · intro hb
          exact hC (by rw [hb]; simp)
        · intro hb
          exact hC (by rw [hb]; simp)
      obtain ⟨h₁, v₁⟩ := ih _ (hn ▸ card_lt_of_mem_nodeSplits hsplit) hbot.1 rfl
      obtain ⟨h₂, v₂⟩ := ih _ (hn ▸ card_sdiff_lt_of_mem_nodeSplits hsplit) hbot.2 rfl
      have hCe : A ∪ (C \ A) = C := union_sdiff_of_subset hAC.subset
      have htree := IsNodeTree.node (hCe.symm ▸ hCA) (hCe.symm ▸ hCCA) disjoint_sdiff h₁ h₂
      have hw := IsBinaryClusterTree.treeWeight_node w h₁.isBinaryClusterTree
        h₂.isBinaryClusterTree disjoint_sdiff
      rw [hCe] at htree hw
      refine ⟨htree, ?_⟩
      rw [hval, v₁, v₂, hw, WithBot.coe_add, WithBot.coe_add]


/-! ### The tables of tripartitions of Algorithm S1 -/

/-- A tripartition `A | B | C` of the species, as the triple `(A, B, C)` of its parts. The tables of
`Place` are indexed by tripartitions, and a rooted node `(C, A)` stands for the tripartition
`(A, C \ A, Cᶜ)`. -/
abbrev Tripartition (X : Type*) := Finset X × Finset X × Finset X

/-- A lookup table from tripartitions to reals: `W t = none` when `W[t]` has not been assigned. -/
private abbrev Table (X : Type*) := Tripartition X → Option ℝ

/-- The search space of `OptimalTreeDP(P, L, W)`: `R` is a rooted binary tree on `P` whose internal
nodes, each with children `A` and `U - A`, have their tripartitions `A|U - A|L - U` in the table,
and `v` is the sum of the table values at its internal nodes. -/
private inductive IsTableTree (W : Table X) (L : Finset X) : Finset X → Finset (Finset X) → ℝ → Prop
  | leaf (x : X) : IsTableTree W L {x} {{x}} 0
  | node {P A : Finset X} {R₁ R₂ : Finset (Finset X)} {v₁ v₂ c : ℝ} (hA : A.Nonempty)
      (hAP : A ⊂ P) (hc : W (A, P \ A, L \ P) = some c) (h₁ : IsTableTree W L A R₁ v₁)
      (h₂ : IsTableTree W L (P \ A) R₂ v₂) :
      IsTableTree W L P (insert P (R₁ ∪ R₂)) (v₁ + v₂ + c)

/-- A tree of the search space is a rooted binary tree on `P`. -/
private theorem IsTableTree.isBinaryClusterTree {W : Table X} {L P : Finset X}
    {R : Finset (Finset X)}
    {v : ℝ} (h : IsTableTree W L P R v) : IsBinaryClusterTree univ P R := by
  induction h with
  | leaf x => exact .leaf x
  | @node P A R₁ R₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    have := IsBinaryClusterTree.node (mem_univ A) (mem_univ (P \ A)) disjoint_sdiff ih₁ ih₂
    rwa [union_sdiff_of_subset hAP.subset] at this

/-- `u` and `v` are the two children of `w` in `R`, `u` the larger one (by number of leaves). -/
private def IsChildPair (R : Finset (Finset X)) (w u v : Finset X) : Prop :=
  u ∈ childClusters R w ∧ v ∈ childClusters R w ∧ u ≠ v ∧ v.card ≤ u.card

/-- `w` is an internal node of `R`: it has two children. -/
private def HasChildPair (R : Finset (Finset X)) (w : Finset X) : Prop := ∃ u v, IsChildPair R w u v

/-- `(u, v) :=` (the larger child of `w`, the smaller child of `w`) (line 16), ties broken by a
fixed choice; `(∅, ∅)` for a leaf. -/
private def childPair (R : Finset (Finset X)) (w : Finset X) : Finset X × Finset X :=
  if h : HasChildPair R w then (h.choose, h.choose_spec.choose) else (∅, ∅)

private theorem childPair_fst_ssubset {R : Finset (Finset X)} {w : Finset X}
    (h : HasChildPair R w) :
    (childPair R w).1 ⊂ w := by
  rw [childPair, dite_eq_left h]
  exact (mem_filter.1 h.choose_spec.choose_spec.1).2.1

private theorem childPair_snd_ssubset {R : Finset (Finset X)} {w : Finset X}
    (h : HasChildPair R w) :
    (childPair R w).2 ⊂ w := by
  rw [childPair, dite_eq_left h]
  exact (mem_filter.1 h.choose_spec.choose_spec.2.1).2.1

/-- The tripartitions that `ColorNode` records in `Place(I, S, 𝒢)`: for each node `w` of `R` with
larger child `u` and smaller child `v`, those of lines 20, 21, 22 and 24; for a leaf, that of
line 14. -/
private def placeEntries (R : Finset (Finset X)) (LS I : Finset X) : Finset (Tripartition X) :=
  R.biUnion fun w =>
    if HasChildPair R w then
      {((childPair R w).1, I ∪ (childPair R w).2, LS \ w),
        (I ∪ (childPair R w).1, (childPair R w).2, LS \ w),
        ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)),
        (w, I, LS \ w)}
    else {(w, I, LS \ w)}

/-! ### The structure of a species tree -/

section Structure

variable {R : Finset (Finset X)} {LS : Finset X}

/-- `childPair` picks the larger and the smaller child of a node with two children. -/
private theorem childPair_spec {w : Finset X} (h : HasChildPair R w) :
    IsChildPair R w (childPair R w).1 (childPair R w).2 := by
  rw [childPair, dite_eq_left h]
  exact h.choose_spec.choose_spec

/-- The two children of a node of a species tree are disjoint clusters of the tree covering it. -/
private theorem isChildPair_union (hR : IsBinaryClusterTree univ LS R) {w u v : Finset X}
    (hw : w ∈ R)
    (h : IsChildPair R w u v) : u ∈ R ∧ v ∈ R ∧ Disjoint u v ∧ u ∪ v = w := by
  obtain ⟨hu, hv, huv, -⟩ := h
  have hc : 2 ≤ w.card := by
    by_contra hc
    have h1 : w.card = 1 := by
      have := card_pos.2 (hR.nonempty w hw)
      omega
    obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    rw [childClusters_singleton_eq_empty hR.nonempty] at hu
    simp at hu
  obtain ⟨B, hB, D, hD, hBD, rfl⟩ := IsBinaryClusterTree.exists_split hR w hw hc
  rw [childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hB hD hBD] at hu hv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact ⟨hB, hD, hBD, rfl⟩
  · exact ⟨hD, hB, hBD.symm, union_comm _ _⟩
  · exact absurd rfl huv

/-- A node of a species tree with at least two species has two children. -/
private theorem hasChildPair_of_two_le_card (hR : IsBinaryClusterTree univ LS R) {w : Finset X}
    (hw : w ∈ R) (hc : 2 ≤ w.card) : HasChildPair R w := by
  obtain ⟨B, hB, D, hD, hBD, rfl⟩ := IsBinaryClusterTree.exists_split hR w hw hc
  have hch := childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hB hD hBD
  have hne : B ≠ D := by
    rintro rfl
    obtain ⟨x, hx⟩ := hR.nonempty B hB
    exact disjoint_left.1 hBD hx hx
  rcases le_total D.card B.card with h | h
  · exact ⟨B, D, by rw [hch]; simp, by rw [hch]; simp, hne, h⟩
  · exact ⟨D, B, by rw [hch]; simp, by rw [hch]; simp, hne.symm, h⟩

/-- A node of a species tree without two children is a leaf. -/
private theorem eq_singleton_of_not_hasChildPair (hR : IsBinaryClusterTree univ LS R) {w : Finset X}
    (hw : w ∈ R) (h : ¬ HasChildPair R w) : ∃ x, w = {x} := by
  have : w.card = 1 := by
    have := card_pos.2 (hR.nonempty w hw)
    by_contra h1
    exact h (hasChildPair_of_two_le_card hR hw (by omega))
  exact card_eq_one.1 this

/-- The subtree of a node with children `u` and `v` is the node with the subtrees of `u` and `v`. -/
private theorem filter_subset_eq_of_isChildPair (hR : IsBinaryClusterTree univ LS R)
    {w u v : Finset X}
    (hw : w ∈ R) (h : IsChildPair R w u v) :
    R.filter (· ⊆ w) = insert w (R.filter (· ⊆ u) ∪ R.filter (· ⊆ v)) := by
  obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw h
  ext E
  simp only [mem_filter, mem_insert, mem_union]
  constructor
  · rintro ⟨hE, hEw⟩
    by_cases hEq : E = w
    · exact Or.inl hEq
    · right
      have hs : E ⊂ u ∪ v := by
        rw [hw']
        exact ssubset_of_subset_of_ne hEw hEq
      rcases subset_or_subset_of_ssubset_union hR.laminar hu hv hE huv hs with h | h
      · exact Or.inl ⟨hE, h⟩
      · exact Or.inr ⟨hE, h⟩
  · rintro (rfl | ⟨hE, hEu⟩ | ⟨hE, hEv⟩)
    · exact ⟨hw, Subset.rfl⟩
    · exact ⟨hE, hEu.trans (by rw [← hw']; exact subset_union_left)⟩
    · exact ⟨hE, hEv.trans (by rw [← hw']; exact subset_union_right)⟩

/-- The subtree of a leaf is the leaf. -/
private theorem filter_subset_singleton (hR : IsBinaryClusterTree univ LS R) {x : X}
    (hx : {x} ∈ R) :
    R.filter (· ⊆ {x}) = {{x}} := by
  ext E
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hE, hEx⟩
    exact (subset_singleton_iff.1 hEx).resolve_left (hR.nonempty E hE).ne_empty
  · rintro rfl
    exact ⟨hx, Subset.rfl⟩

/-- The subtree of the root is the tree. -/
private theorem filter_subset_root (hR : IsBinaryClusterTree univ LS R) : R.filter (· ⊆ LS) = R :=
  filter_true_of_mem fun U hU => hR.subset U hU

end Structure

/-! ### Placements, recursively -/

section Placements

variable {R : Finset (Finset X)} {LS : Finset X} {i : X}

/-- Placing `i` above a node under the larger child `u` of `w`. -/
private theorem place_filter_of_subset_fst (hR : IsBinaryClusterTree univ LS R) {w u v : Finset X}
    (hw : w ∈ R) (h : IsChildPair R w u v) {U : Finset X} (hU : U ∈ R) (hUu : U ⊆ u) :
    place (R.filter (· ⊆ w)) U i =
      insert (insert i w) (place (R.filter (· ⊆ u)) U i ∪ R.filter (· ⊆ v)) := by
  obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw h
  have hdec := filter_subset_eq_of_isChildPair hR hw h
  have huw : u ⊆ w := by rw [← hw']; exact subset_union_left
  have hvw : v ⊆ w := by rw [← hw']; exact subset_union_right
  have hnot : ∀ V ⊆ v, ¬ U ⊆ V := by
    intro V hVv hUV
    obtain ⟨x, hx⟩ := hR.nonempty U hU
    exact disjoint_left.1 huv (hUu hx) (hVv (hUV hx))
  ext E
  rw [mem_insert, mem_union, mem_place, mem_place]
  constructor
  · rintro (h | h | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · rw [hdec] at hV
      rcases mem_insert.1 hV with rfl | hV
      · left
        rw [ite_eq_left (hUu.trans huw)]
      · rcases mem_union.1 hV with hV | hV
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨V, hV, rfl⟩)))
        · right; right
          rw [ite_eq_right (hnot V (mem_filter.1 hV).2)]
          exact hV
  · rintro (rfl | (h | h | ⟨V, hV, rfl⟩) | hE)
    · exact Or.inr (Or.inr ⟨w, mem_filter.2 ⟨hw, Subset.rfl⟩, by rw [ite_eq_left (hUu.trans huw)]⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨V, mem_filter.2 ⟨(mem_filter.1 hV).1, (mem_filter.1 hV).2.trans huw⟩,
        rfl⟩)
    · refine Or.inr (Or.inr ⟨E, mem_filter.2 ⟨(mem_filter.1 hE).1, (mem_filter.1 hE).2.trans hvw⟩,
        ?_⟩)
      rw [ite_eq_right (hnot E (mem_filter.1 hE).2)]

/-- Placing `i` above a node under the smaller child `v` of `w`. -/
private theorem place_filter_of_subset_snd (hR : IsBinaryClusterTree univ LS R) {w u v : Finset X}
    (hw : w ∈ R) (h : IsChildPair R w u v) {U : Finset X} (hU : U ∈ R) (hUv : U ⊆ v) :
    place (R.filter (· ⊆ w)) U i =
      insert (insert i w) (R.filter (· ⊆ u) ∪ place (R.filter (· ⊆ v)) U i) := by
  obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw h
  have hdec := filter_subset_eq_of_isChildPair hR hw h
  have huw : u ⊆ w := by rw [← hw']; exact subset_union_left
  have hvw : v ⊆ w := by rw [← hw']; exact subset_union_right
  have hnot : ∀ V ⊆ u, ¬ U ⊆ V := by
    intro V hVu hUV
    obtain ⟨x, hx⟩ := hR.nonempty U hU
    exact disjoint_left.1 huv (hVu (hUV hx)) (hUv hx)
  ext E
  rw [mem_insert, mem_union, mem_place, mem_place]
  constructor
  · rintro (h | h | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rw [hdec] at hV
      rcases mem_insert.1 hV with rfl | hV
      · left
        rw [ite_eq_left (hUv.trans hvw)]
      · rcases mem_union.1 hV with hV | hV
        · right; left
          rw [ite_eq_right (hnot V (mem_filter.1 hV).2)]
          exact hV
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨V, hV, rfl⟩)))
  · rintro (rfl | hE | (h | h | ⟨V, hV, rfl⟩))
    · exact Or.inr (Or.inr ⟨w, mem_filter.2 ⟨hw, Subset.rfl⟩, by rw [ite_eq_left (hUv.trans hvw)]⟩)
    · refine Or.inr (Or.inr ⟨E, mem_filter.2 ⟨(mem_filter.1 hE).1, (mem_filter.1 hE).2.trans huw⟩,
        ?_⟩)
      rw [ite_eq_right (hnot E (mem_filter.1 hE).2)]
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨V, mem_filter.2 ⟨(mem_filter.1 hV).1, (mem_filter.1 hV).2.trans hvw⟩,
        rfl⟩)

omit [Fintype X] in
/-- Placing `i` above the root `w` of a subtree. -/
private theorem place_filter_self {w : Finset X} (hw : w ∈ R) :
    place (R.filter (· ⊆ w)) w i = insert (insert i w) (R.filter (· ⊆ w) ∪ {{i}}) := by
  ext E
  rw [mem_insert, mem_union, mem_singleton, mem_place]
  constructor
  · rintro (h | rfl | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨hw, Subset.rfl⟩))
    · by_cases hwV : w ⊆ V
      · have : V = w := Subset.antisymm (mem_filter.1 hV).2 hwV
        subst this
        left
        rw [ite_eq_left hwV]
      · right; left
        rw [ite_eq_right hwV]
        exact hV
  · rintro (rfl | hE | h)
    · exact Or.inr (Or.inr ⟨w, mem_filter.2 ⟨hw, Subset.rfl⟩, by rw [ite_eq_left Subset.rfl]⟩)
    · by_cases hEw : E = w
      · exact Or.inr (Or.inl hEw)
      · refine Or.inr (Or.inr ⟨E, hE, ?_⟩)
        rw [ite_eq_right fun h => hEw (Subset.antisymm (mem_filter.1 hE).2 h)]
    · exact Or.inl h

end Placements

/-! ### The trees of a table -/

section TableTrees

omit [Fintype X] in
/-- A node of the search space built from two disjoint nonempty parts with a table entry. -/
private theorem IsTableTree.node_of {W : Table X} {L : Finset X} {P A B : Finset X}
    {R₁ R₂ : Finset (Finset X)} {v₁ v₂ : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) (hP : A ∪ B = P)
    (hc : (W (A, B, L \ P)).isSome) (h₁ : IsTableTree W L A R₁ v₁)
    (h₂ : IsTableTree W L B R₂ v₂) : ∃ v, IsTableTree W L P (insert P (R₁ ∪ R₂)) v := by
  subst hP
  have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
  have hAP : A ⊂ A ∪ B := by
    obtain ⟨x, hx⟩ := hB
    exact (ssubset_iff_of_subset subset_union_left).2
      ⟨x, mem_union_right _ hx, fun h => disjoint_left.1 hAB h hx⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  rw [← hsd] at h₂
  have hc' : W (A, (A ∪ B) \ A, L \ (A ∪ B)) = some c := by rw [hsd]; exact hc
  exact ⟨_, .node hA hAP hc' h₁ h₂⟩

/-- At every internal node of a tree of the search space, with children `A` and `U - A`, the table
holds `A|U - A|L - U` or `U - A|A|L - U`. -/
private theorem IsTableTree.isSome_of_mem_childClusters {W : Table X} {L : Finset X} {P : Finset X}
    {Q : Finset (Finset X)} {v : ℝ}
    (h : IsTableTree W L P Q v) : ∀ U ∈ Q, ∀ A ∈ childClusters Q U,
      (W (A, U \ A, L \ U)).isSome ∨ (W (U \ A, A, L \ U)).isSome := by
  induction h with
  | leaf x =>
    intro U hU A hA
    rw [mem_singleton] at hU
    rw [hU, childClusters_singleton_eq_empty (fun V hV => by
      rw [mem_singleton] at hV; rw [hV]; exact singleton_nonempty x)] at hA
    simp at hA
  | @node P A R₁ R₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    intro U hU A' hA'
    have hQ := (IsTableTree.node hA hAP hc h₁ h₂).isBinaryClusterTree
    have hQ₁ := h₁.isBinaryClusterTree
    have hQ₂ := h₂.isBinaryClusterTree
    have hsub₁ : R₁ ⊆ insert P (R₁ ∪ R₂) := fun V hV => mem_insert_of_mem (mem_union_left _ hV)
    have hsub₂ : R₂ ⊆ insert P (R₁ ∪ R₂) := fun V hV => mem_insert_of_mem (mem_union_right _ hV)
    rcases mem_insert.1 hU with hUP | hU
    · rw [hUP] at hA' ⊢
      have hch := childClusters_eq_pair_of_laminar hQ.laminar hQ.nonempty
        (hsub₁ hQ₁.self_mem) (hsub₂ hQ₂.self_mem) (disjoint_sdiff (s := A) (t := P))
      rw [union_sdiff_of_subset hAP.subset] at hch
      rw [hch, mem_insert, mem_singleton] at hA'
      rcases hA' with rfl | rfl
      · left
        rw [hc]
        rfl
      · right
        rw [Finset.sdiff_sdiff_eq_self hAP.subset, hc]
        rfl
    · rcases mem_union.1 hU with hU | hU
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQ₁ hsub₁ hQ.laminar hQ.nonempty hU]
          at hA'
        exact ih₁ U hU A' hA'
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQ₂ hsub₂ hQ.laminar hQ.nonempty hU]
          at hA'
        exact ih₂ U hU A' hA'

end TableTrees

/-! ### The search space of the dynamic program in `Place` -/

section SearchSpace

variable {R : Finset (Finset X)} {LS : Finset X} {i : X}

omit [Fintype X] in
/-- The third part `L - (w ∪ {i})` of a tripartition of `Place`. -/
private theorem union_singleton_sdiff_insert (hi : i ∉ LS) (w : Finset X) :
    (LS ∪ {i}) \ insert i w = LS \ w := by
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton, mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · exact absurd (Or.inl h1) h2
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inl h1, ?_⟩
    rintro (rfl | h)
    · exact hi h1
    · exact h2 h

omit [Fintype X] in
/-- The third part `L - w` of a tripartition of `Place`, for `i ∉ w`. -/
private theorem union_singleton_sdiff_of_notMem {w : Finset X} (hiw : i ∉ w) :
    (LS ∪ {i}) \ w = {i} ∪ (LS \ w) := by
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton]
  constructor
  · rintro ⟨h1 | rfl, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨Or.inr rfl, hiw⟩
    · exact ⟨Or.inl h1, h2⟩

omit [Fintype X] in
/-- `w ∪ {i}` is `insert i w`. -/
private theorem union_singleton_eq_insert (w : Finset X) : w ∪ {i} = insert i w := by
  rw [insert_eq, union_comm]

/-- The tripartition of line 24 (line 14 at a leaf) is an entry of `placeEntries`. -/
private theorem mem_placeEntries_self {I w : Finset X} (hw : w ∈ R) :
    (w, I, LS \ w) ∈ placeEntries R LS I := by
  refine mem_biUnion.2 ⟨w, hw, ?_⟩
  split_ifs <;> simp

/-- The tripartitions of lines 20, 21, 22 are entries of `placeEntries`. -/
private theorem mem_placeEntries_of_hasChildPair {I w : Finset X} (hw : w ∈ R)
    (h : HasChildPair R w) :
    ((childPair R w).1, I ∪ (childPair R w).2, LS \ w) ∈ placeEntries R LS I ∧
      (I ∪ (childPair R w).1, (childPair R w).2, LS \ w) ∈ placeEntries R LS I ∧
      ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)) ∈ placeEntries R LS I := by
  refine ⟨mem_biUnion.2 ⟨w, hw, ?_⟩, mem_biUnion.2 ⟨w, hw, ?_⟩, mem_biUnion.2 ⟨w, hw, ?_⟩⟩ <;>
    rw [ite_eq_left h] <;> simp

/-- The placements on the subtrees of `S` are trees of the search space, the subtrees too. -/
private theorem isTableTree_place_aux (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X}
    (hdom : ∀ t ∈ placeEntries R LS {i}, (W t).isSome) :
    ∀ n, ∀ w ∈ R, w.card = n → (∃ v, IsTableTree W (LS ∪ {i}) w (R.filter (· ⊆ w)) v) ∧
      ∀ U ∈ R, U ⊆ w → ∃ v,
        IsTableTree W (LS ∪ {i}) (insert i w) (place (R.filter (· ⊆ w)) U i) v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  have hiw : i ∉ w := fun h => hi (hR.subset w hw h)
  have hwne := hR.nonempty w hw
  -- the new node above `w` (line 24, or line 14 at a leaf)
  have hnew : (∃ v, IsTableTree W (LS ∪ {i}) w (R.filter (· ⊆ w)) v) →
      ∃ v, IsTableTree W (LS ∪ {i}) (insert i w) (place (R.filter (· ⊆ w)) w i) v := by
    rintro ⟨v, hv⟩
    rw [place_filter_self hw]
    refine IsTableTree.node_of hwne (singleton_nonempty i) (disjoint_singleton_right.2 hiw)
      (union_singleton_eq_insert w) ?_ hv (.leaf i)
    rw [union_singleton_sdiff_insert hi]
    exact hdom _ (mem_placeEntries_self hw)
  by_cases hch : HasChildPair R w
  · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec hch)
    have hdec := filter_subset_eq_of_isChildPair hR hw (childPair_spec hch)
    have hent := mem_placeEntries_of_hasChildPair (I := {i}) (LS := LS) hw hch
    set u := (childPair R w).1 with hu_def
    set v := (childPair R w).2 with hv_def
    have hcu : u.card < n := hn ▸ card_lt_card (childPair_fst_ssubset hch)
    have hcv : v.card < n := hn ▸ card_lt_card (childPair_snd_ssubset hch)
    obtain ⟨⟨vu, htu⟩, hpu⟩ := ih _ hcu u hu rfl
    obtain ⟨⟨vv, htv⟩, hpv⟩ := ih _ hcv v hv rfl
    have hiu : i ∉ u := fun h => hiw (hw' ▸ mem_union_left _ h)
    have hiv : i ∉ v := fun h => hiw (hw' ▸ mem_union_right _ h)
    have hune := hR.nonempty u hu
    have hvne := hR.nonempty v hv
    -- the node `w` itself (line 22)
    have hself : ∃ v, IsTableTree W (LS ∪ {i}) w (R.filter (· ⊆ w)) v := by
      rw [hdec]
      refine IsTableTree.node_of hune hvne huv hw' ?_ htu htv
      rw [union_singleton_sdiff_of_notMem hiw]
      exact hdom _ hent.2.2
    refine ⟨hself, fun U hU hUw => ?_⟩
    by_cases hUe : U = w
    · subst hUe
      exact hnew hself
    have hs : U ⊂ u ∪ v := by
      rw [hw']
      exact ssubset_of_subset_of_ne hUw hUe
    rcases subset_or_subset_of_ssubset_union hR.laminar hu hv hU huv hs with hUu | hUv
    · -- `i` under `u` (line 21)
      obtain ⟨v₁, ht₁⟩ := hpu U hU hUu
      rw [place_filter_of_subset_fst hR hw (childPair_spec hch) hU hUu]
      refine IsTableTree.node_of (insert_nonempty i u) hvne ?_ ?_ ?_ ht₁ htv
      · exact disjoint_insert_left.2 ⟨fun h => hiv h, huv⟩
      · rw [insert_union, hw']
      · rw [union_singleton_sdiff_insert hi, insert_eq]
        exact hdom _ hent.2.1
    · -- `i` under `v` (line 20)
      obtain ⟨v₂, ht₂⟩ := hpv U hU hUv
      rw [place_filter_of_subset_snd hR hw (childPair_spec hch) hU hUv]
      refine IsTableTree.node_of hune (insert_nonempty i v) ?_ ?_ ?_ htu ht₂
      · exact disjoint_insert_right.2 ⟨hiu, huv⟩
      · rw [union_insert, hw']
      · rw [union_singleton_sdiff_insert hi, insert_eq]
        exact hdom _ hent.1
  · obtain ⟨x, rfl⟩ := eq_singleton_of_not_hasChildPair hR hw hch
    have hself : ∃ v, IsTableTree W (LS ∪ {i}) {x} (R.filter (· ⊆ {x})) v := by
      rw [filter_subset_singleton hR hw]
      exact ⟨0, .leaf x⟩
    refine ⟨hself, fun U hU hUw => ?_⟩
    have hUe : U = {x} :=
      (subset_singleton_iff.1 hUw).resolve_left (hR.nonempty U hU).ne_empty
    subst hUe
    exact hnew hself

/-- The trees of the search space on subsets of `L_S ∪ {i}`: the subtrees of `S` when they avoid
`i`, and `{i}` or the placements of `i` on subtrees of `S` otherwise. -/
private theorem mem_placements_aux (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS) {W : Table X}
    (hdom : ∀ t, (W t).isSome → t ∈ placeEntries R LS {i}) {P : Finset X}
    {Q : Finset (Finset X)} {v : ℝ} (h : IsTableTree W (LS ∪ {i}) P Q v) :
    P ⊆ LS ∪ {i} → (i ∉ P → P ∈ R ∧ Q = R.filter (· ⊆ P)) ∧
      (i ∈ P → (P = {i} ∧ Q = {{i}}) ∨
        ∃ w ∈ R, P = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧ Q = place (R.filter (· ⊆ w)) U i) := by
  induction h with
  | leaf x =>
    intro hP
    have hx : x ∈ LS ∪ {i} := hP (mem_singleton_self x)
    refine ⟨fun hix => ?_, fun hix => ?_⟩
    · have hxi : x ≠ i := fun h => hix (h ▸ mem_singleton_self x)
      have hxL : x ∈ LS := by
        rcases mem_union.1 hx with h | h
        · exact h
        · exact absurd (mem_singleton.1 h) hxi
      have hxR := hR.singleton_mem x hxL
      exact ⟨hxR, (filter_subset_singleton hR hxR).symm⟩
    · rw [mem_singleton] at hix
      subst hix
      exact Or.inl ⟨rfl, rfl⟩
  | @node P A Q₁ Q₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    intro hP
    have hent := hdom _ (by rw [hc]; rfl)
    obtain ⟨w, hw, hmem⟩ := mem_biUnion.1 hent
    have IH₁ := ih₁ (hAP.subset.trans hP)
    have IH₂ := ih₂ (sdiff_subset.trans hP)
    have hPeq : A ∪ (P \ A) = P := union_sdiff_of_subset hAP.subset
    have hiw : i ∉ w := fun h => hi (hR.subset w hw h)
    have hwne := hR.nonempty w hw
    -- `{i}` is not `insert i w'` for a cluster `w'` of `S`
    have hnot : ∀ w' ∈ R, {i} ≠ insert i w' := by
      intro w' hw' he
      obtain ⟨y, hy⟩ := hR.nonempty w' hw'
      have : y ∈ ({i} : Finset X) := he ▸ mem_insert_of_mem hy
      rw [mem_singleton] at this
      subst this
      exact hi (hR.subset w' hw' hy)
    -- the new node above `w`: `A = w`, `P - A = {i}`
    have hcase24 : A = w → P \ A = {i} →
        (i ∉ P → P ∈ R ∧ insert P (Q₁ ∪ Q₂) = R.filter (· ⊆ P)) ∧
        (i ∈ P → (P = {i} ∧ insert P (Q₁ ∪ Q₂) = {{i}}) ∨
          ∃ w ∈ R, P = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧
            insert P (Q₁ ∪ Q₂) = place (R.filter (· ⊆ w)) U i) := by
      intro hAw hBi
      have hPw : P = insert i w := by
        rw [← hPeq, hBi, hAw, union_singleton_eq_insert]
      have hQ₁ := (IH₁.1 (hAw ▸ hiw)).2
      have hQ₂ : Q₂ = {{i}} := by
        rcases IH₂.2 (hBi ▸ mem_singleton_self i) with ⟨-, h⟩ | ⟨w', hw', he, -⟩
        · exact h
        · exact absurd (hBi ▸ he) (hnot w' hw')
      refine ⟨fun h => absurd (hPw ▸ mem_insert_self i w) h, fun _ => Or.inr ⟨w, hw, hPw, w, hw,
        Subset.rfl, ?_⟩⟩
      rw [hQ₁, hQ₂, hAw, place_filter_self hw, hPw]
    split_ifs at hmem with hch
    · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec hch)
      have hdec := filter_subset_eq_of_isChildPair hR hw (childPair_spec hch)
      set u := (childPair R w).1 with hu_def
      set v := (childPair R w).2 with hv_def
      have hiu : i ∉ u := fun h => hiw (hw' ▸ mem_union_left _ h)
      have hiv : i ∉ v := fun h => hiw (hw' ▸ mem_union_right _ h)
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hAu, hBv, -⟩ | ⟨hAu, hBv, -⟩ | ⟨hAu, hBv, -⟩ | ⟨hAw, hBi, -⟩
      · -- line 20: `i` under `v`
        have hPw : P = insert i w := by
          rw [← hPeq, hBv, hAu, ← hw', ← insert_eq, union_insert]
        have hQ₁ := (IH₁.1 (hAu ▸ hiu)).2
        obtain ⟨w', hw'R, he, U, hU, hUw', hQ₂⟩ :
            ∃ w ∈ R, P \ A = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧ Q₂ = place (R.filter (· ⊆ w)) U i := by
          rcases IH₂.2 (by rw [hBv]; exact mem_union_left _ (mem_singleton_self i)) with
            ⟨he, -⟩ | h
          · exfalso
            obtain ⟨y, hy⟩ := hR.nonempty v hv
            have : y ∈ P \ A := by rw [hBv]; exact mem_union_right _ hy
            rw [he, mem_singleton] at this
            subst this
            exact hiv hy
          · exact h
        have hw'v : w' = v := by
          rw [hBv, ← insert_eq] at he
          have hiw' : i ∉ w' := fun h => hi (hR.subset w' hw'R h)
          rw [← erase_insert hiw', ← he, erase_insert hiv]
        subst hw'v
        refine ⟨fun h => absurd (hPw ▸ mem_insert_self i w) h, fun _ => Or.inr ⟨w, hw, hPw, U, hU,
          hUw'.trans (hw' ▸ subset_union_right), ?_⟩⟩
        rw [place_filter_of_subset_snd hR hw (childPair_spec hch) hU hUw', hQ₁, hQ₂, hAu, hPw]
      · -- line 21: `i` under `u`
        have hPw : P = insert i w := by
          rw [← hPeq, hBv, hAu, ← hw', ← insert_eq, insert_union]
        have hQ₂ := (IH₂.1 (hBv ▸ hiv)).2
        obtain ⟨w', hw'R, he, U, hU, hUw', hQ₁⟩ :
            ∃ w ∈ R, A = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧ Q₁ = place (R.filter (· ⊆ w)) U i := by
          rcases IH₁.2 (by rw [hAu]; exact mem_union_left _ (mem_singleton_self i)) with
            ⟨he, -⟩ | h
          · exfalso
            obtain ⟨y, hy⟩ := hR.nonempty u hu
            have : y ∈ A := by rw [hAu]; exact mem_union_right _ hy
            rw [he, mem_singleton] at this
            subst this
            exact hiu hy
          · exact h
        have hw'u : w' = u := by
          rw [hAu, ← insert_eq] at he
          have hiw' : i ∉ w' := fun h => hi (hR.subset w' hw'R h)
          rw [← erase_insert hiw', ← he, erase_insert hiu]
        subst hw'u
        refine ⟨fun h => absurd (hPw ▸ mem_insert_self i w) h, fun _ => Or.inr ⟨w, hw, hPw, U, hU,
          hUw'.trans (hw' ▸ subset_union_left), ?_⟩⟩
        rw [place_filter_of_subset_fst hR hw (childPair_spec hch) hU hUw', hQ₁, hQ₂, hBv, hPw]
      · -- line 22: the node `w` with `i` elsewhere
        have hPw : P = w := by rw [← hPeq, hBv, hAu, hw']
        have hQ₁ := (IH₁.1 (hAu ▸ hiu)).2
        have hQ₂ := (IH₂.1 (hBv ▸ hiv)).2
        refine ⟨fun _ => ⟨hPw ▸ hw, ?_⟩, fun h => absurd (hPw ▸ h) hiw⟩
        rw [hPw, hdec, hQ₁, hQ₂, hBv, hAu]
      · exact hcase24 hAw hBi
    · simp only [mem_singleton, Prod.mk.injEq] at hmem
      exact hcase24 hmem.1 hmem.2.1

/-- The trees of the search space are placements, for a table with entries among `placeEntries`. -/
private theorem mem_placements_of_isTableTree (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X} (hdom : ∀ t, (W t).isSome → t ∈ placeEntries R LS {i})
    {P : Finset (Finset X)} {v : ℝ} (h : IsTableTree W (LS ∪ {i}) (LS ∪ {i}) P v) :
    P ∈ placements R i := by
  rcases (mem_placements_aux hR hi hdom h Subset.rfl).2
      (mem_union_right _ (mem_singleton_self i)) with ⟨he, -⟩ | ⟨w, hw, he, U, hU, -, rfl⟩
  · exfalso
    obtain ⟨y, hy⟩ := hR.nonempty LS hR.self_mem
    have : y ∈ LS ∪ {i} := mem_union_left _ hy
    rw [he, mem_singleton] at this
    subst this
    exact hi hy
  · have hiw : i ∉ w := fun h => hi (hR.subset w hw h)
    have hwL : w = LS := by
      rw [← erase_insert hiw, ← he, union_singleton_eq_insert, erase_insert hi]
    subst hwL
    rw [filter_subset_root hR]
    exact mem_image.2 ⟨U, hU, rfl⟩

/-- Proposition 6 of Zhang, Mirarab 2022 (`wastral:supp:prop6`), in the form that the dynamic
program uses, for any table containing the entries that `Place` records (`placeEntries`): the
tripartitions of the internal nodes of every placement of `i` onto `S` are in the table, so every
placement is a tree of the search space of `OptimalTreeDP`. -/
private theorem isTableTree_of_mem_placements (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X} (hdom : ∀ t ∈ placeEntries R LS {i}, (W t).isSome) {P : Finset (Finset X)}
    (hP : P ∈ placements R i) : ∃ v, IsTableTree W (LS ∪ {i}) (LS ∪ {i}) P v := by
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hP
  obtain ⟨-, h⟩ := isTableTree_place_aux hR hi hdom _ LS hR.self_mem rfl
  obtain ⟨v, hv⟩ := h U hU (hR.subset U hU)
  rw [filter_subset_root hR, ← union_singleton_eq_insert] at hv
  exact ⟨v, hv⟩

end SearchSpace

/-! ### The placements as trees over allowed nodes -/

/-- The table with an entry `0` at each tripartition of `placeEntries`. -/
private def placeTable (R : Finset (Finset X)) (C : Finset X) (i : X) : Table X :=
  fun t => if t ∈ placeEntries R C {i} then some 0 else none

/-- The entries of `placeTable` are those of `placeEntries`. -/
private theorem placeTable_isSome_iff (R : Finset (Finset X)) (C : Finset X) (i : X)
    (t : Tripartition X) :
    (placeTable R C i t).isSome ↔ t ∈ placeEntries R C {i} := by
  unfold placeTable
  split_ifs with h <;> simp [h]

/-- A tree of the search space of a table is a tree over its own nodes. -/
private theorem IsTableTree.isNodeTree {W : Table X} {L D : Finset X} {Q : Finset (Finset X)}
    {v : ℝ}
    (h : IsTableTree W L D Q v) {𝒩 : Finset (Finset X × Finset X)} (h𝒩 : rootedNodes Q ⊆ 𝒩) :
    IsNodeTree 𝒩 D Q :=
  (IsBinaryClusterTree.isNodeTree_rootedNodes h.isBinaryClusterTree).mono h𝒩

/-- A tree over the nodes of the placements is a tree of the search space of `placeTable`. -/
private theorem IsNodeTree.isTableTree_placeTable {R : Finset (Finset X)} {C : Finset X} {i : X}
    (hR : IsBinaryClusterTree univ C R) (hi : i ∉ C) {D : Finset X} {Q : Finset (Finset X)}
    (h : IsNodeTree (placementNodes R i) D Q) :
    ∃ v, IsTableTree (placeTable R C i) (C ∪ {i}) D Q v := by
  induction h with
  | leaf x => exact ⟨0, .leaf x⟩
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    obtain ⟨vA, hTA⟩ := ihA
    obtain ⟨vB, hTB⟩ := ihB
    have hAne := hRA.isBinaryClusterTree.nonempty A hRA.isBinaryClusterTree.self_mem
    have hBne := hRB.isBinaryClusterTree.nonempty B hRB.isBinaryClusterTree.self_mem
    obtain ⟨P, hP, hAP⟩ := mem_biUnion.1 hA
    obtain ⟨hU, hAch⟩ := mem_rootedNodes.1 hAP
    obtain ⟨v, hT⟩ := isTableTree_of_mem_placements hR hi
      (fun t ht => (placeTable_isSome_iff R C i t).2 ht) hP
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    rcases hT.isSome_of_mem_childClusters _ hU A hAch with h | h
    · rw [hsd] at h
      exact IsTableTree.node_of hAne hBne hAB rfl h hTA hTB
    · rw [hsd] at h
      obtain ⟨v', h'⟩ := IsTableTree.node_of hBne hAne hAB.symm (union_comm B A) h hTB hTA
      rw [union_comm RB RA] at h'
      exact ⟨v', h'⟩

/-! ### Rootings at a taxon -/

/-- The rooting of a binary tree on at least two taxa at a taxon is a binary cluster tree on all the
taxa. -/
theorem isBinaryClusterTree_rootedAt {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (x₀ : X) : IsBinaryClusterTree univ univ (rootedAt T x₀) := by
  obtain ⟨G, hG, rfl⟩ := isBinaryTree_iff.1 hT
  have hx : {x₀} ∈ unroot G := mem_unroot.2 (Or.inl ⟨hG.1.2.1 x₀, fun h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega⟩)
  have hb := (counts_reroot_spec hG hX hx).1
  have he : rootedAt (unroot G) x₀ = counts_reroot (unroot G) {x₀} := by
    ext C
    rw [mem_rootedAt, counts_mem_reroot]
    constructor
    · rintro (rfl | rfl | ⟨hC, hxC⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, Or.inl Subset.rfl⟩
      · refine Or.inr ⟨hC, Or.inr fun y hy => mem_compl.2 fun h => hxC ?_⟩
        rw [mem_singleton] at h
        exact h ▸ hy
    · rintro (rfl | ⟨hC, hsub | hsub⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((subset_singleton_iff.1 hsub).resolve_left
          (counts_nonempty_of_mem_unroot hG.1 hC).1.ne_empty))
      · exact Or.inr (Or.inr ⟨hC, fun h => mem_compl.1 (hsub h) (mem_singleton_self x₀)⟩)
  rw [he]
  obtain ⟨hH, hbin⟩ := isBinaryHierarchy_iff_card_childClusters.1 hb
  exact .of_isHierarchy hH hbin fun _ _ _ => mem_univ _

/-- The children of the root of a rooting at `x₀`: `{x₀}` and its complement. -/
theorem childClusters_rootedAt_univ {T : Finset (Finset X)} (hT : IsSplitFamily T) (x₀ : X) :
    childClusters (rootedAt T x₀) univ = {{x₀}, {x₀}ᶜ} :=
  (rootedAt_isHierarchy hT x₀).childClusters_eq_pair (mem_rootedAt.2 (Or.inr (Or.inl rfl)))
    (mem_rootedAt.2 (Or.inr (Or.inr ⟨hT.compl_mem _ (hT.singleton_mem x₀), by simp⟩)))
    disjoint_compl_right (union_compl _)

/-- When the root has the children `{x₀}` and `{x₀}ᶜ`, each vertex of the unrooted tree is
`Uᶜ | A | A'` for a cluster `U ∌ x₀` with children `A`, `A'`. -/
theorem eq_insert_childClusters_of_isVertexPartition {R : Finset (Finset X)} {x₀ : X}
    (hR : IsBinaryClusterTree univ univ R) (hroot : childClusters R univ = {{x₀}, {x₀}ᶜ})
    {P : Finset (Finset X)} (hP : IsVertexPartition (unroot R) P) :
    ∃ U ∈ R, U ≠ univ ∧ 2 ≤ U.card ∧ x₀ ∉ U ∧ P = insert Uᶜ (childClusters R U) := by
  have hx₀R : {x₀} ∈ R :=
    (mem_childClusters.1 (by rw [hroot]; simp : {x₀} ∈ childClusters R univ)).1
  have hx₀cR : {x₀}ᶜ ∈ R :=
    (mem_childClusters.1 (by rw [hroot]; simp : {x₀}ᶜ ∈ childClusters R univ)).1
  -- the clusters containing `x₀` are `univ` and `{x₀}`
  have hF2 : ∀ V ∈ R, x₀ ∈ V → V = univ ∨ V = {x₀} := by
    intro V hV hxV
    by_cases hVu : V = univ
    · exact Or.inl hVu
    right
    have hs : V ⊂ {x₀} ∪ {x₀}ᶜ := by
      rw [union_compl]
      exact ssubset_univ_iff.2 hVu
    rcases subset_or_subset_of_ssubset_union hR.laminar hx₀R hx₀cR hV disjoint_compl_right hs
      with h | h
    · exact Subset.antisymm h (singleton_subset_iff.2 hxV)
    · exact absurd (h hxV) (by simp)
  -- the sides avoiding `x₀` are clusters
  have hF3 : ∀ B ∈ unroot R, x₀ ∉ B → B ∈ R := by
    intro B hB hxB
    rcases mem_unroot.1 hB with ⟨h, -⟩ | ⟨h, hne⟩
    · exact h
    · rcases hF2 _ h (mem_compl.2 hxB) with h' | h'
      · exact absurd h' hne
      · rw [← compl_compl B, h']
        exact hx₀cR
  have hnonempty : ∀ B ∈ P, B.Nonempty := by
    intro B hB
    rcases mem_unroot.1 (hP.mem B hB) with ⟨h, -⟩ | ⟨-, hne⟩
    · exact hR.nonempty B h
    · exact (compl_ne_univ_iff_nonempty B).1 hne
  have heq : ∀ B ∈ P, ∀ B' ∈ P, ∀ x, x ∈ B → x ∈ B' → B = B' := by
    intro B hB B' hB' x hx hx'
    by_contra hne
    exact disjoint_left.1 (hP.pairwiseDisjoint B hB B' hB' hne) hx hx'
  obtain ⟨B₀, hB₀, hxB₀⟩ := hP.exists_mem_block x₀
  set U := B₀ᶜ with hU_def
  have hxU : x₀ ∉ U := by simp [hU_def, hxB₀]
  have hUR : U ∈ R := hF3 U (compl_mem_unroot.2 (hP.mem B₀ hB₀)) hxU
  have hUu : U ≠ univ := fun h => hxU (h ▸ mem_univ x₀)
  have hinU : ∀ B ∈ P, B ≠ B₀ → B ⊆ U := fun B hB hne x hx =>
    mem_compl.2 fun hx' => hne (heq B hB B₀ hB₀ x hx hx')
  -- two blocks other than `B₀`
  have h2 : 2 ≤ (P.erase B₀).card := by
    have := hP.three_le
    rw [card_erase_of_mem hB₀]
    omega
  obtain ⟨B₁, hB₁, B₂, hB₂, h12⟩ := one_lt_card.1 h2
  obtain ⟨hB₁0, hB₁P⟩ := mem_erase.1 hB₁
  obtain ⟨hB₂0, hB₂P⟩ := mem_erase.1 hB₂
  have hUc : 2 ≤ U.card := by
    have hd : Disjoint B₁ B₂ := hP.pairwiseDisjoint B₁ hB₁P B₂ hB₂P h12
    have := card_le_card (union_subset (hinU B₁ hB₁P hB₁0) (hinU B₂ hB₂P hB₂0))
    rw [card_union_of_disjoint hd] at this
    have := card_pos.2 (hnonempty B₁ hB₁P)
    have := card_pos.2 (hnonempty B₂ hB₂P)
    omega
  obtain ⟨A, hA, A', hA', hAA', hU⟩ := IsBinaryClusterTree.exists_split hR U hUR hUc
  have hch := childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hA hA' hAA'
  rw [hU] at hch
  -- each child of `U` is a block
  have key : ∀ A A', A ∈ R → A' ∈ R → Disjoint A A' → A ∪ A' = U → A ∈ P := by
    intro A A' hA hA' hAA' hU
    have hAne := hR.nonempty A hA
    have hA'ne := hR.nonempty A' hA'
    have hAU : A ⊂ U := by
      rw [← hU]
      obtain ⟨y, hy⟩ := hA'ne
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨y, mem_union_right _ hy, fun h => disjoint_left.1 hAA' h hy⟩
    have hAu : A ≠ univ := fun h => hUu (Subset.antisymm (subset_univ U) (h ▸ hAU.subset))
    rcases hP.edge_in_block A (mem_unroot.2 (Or.inl ⟨hA, hAu⟩)) with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
    · obtain ⟨y, hy⟩ := hAne
      have hBB₀ : B ≠ B₀ := by
        rintro rfl
        exact mem_compl.1 (hAU.subset hy) (hAB hy)
      have hBU := hinU B hB hBB₀
      have hBR : B ∈ R := hF3 B (hP.mem B hB) fun h => hxU (hBU h)
      have hBne : B ≠ U := by
        intro hBU'
        obtain ⟨B₃, hB₃, hB₃ne⟩ : ∃ B₃ ∈ P, B₃ ≠ B₀ ∧ B₃ ≠ B := by
          by_cases h1 : B₁ = B
          · exact ⟨B₂, hB₂P, hB₂0, fun h => h12 (h1.trans h.symm)⟩
          · exact ⟨B₁, hB₁P, hB₁0, h1⟩
        obtain ⟨z, hz⟩ := hnonempty B₃ hB₃
        have hzB : z ∈ B := hBU' ▸ hinU B₃ hB₃ hB₃ne.1 hz
        exact hB₃ne.2 (heq B₃ hB₃ B hB z hz hzB)
      have hBs : B ⊂ A ∪ A' := by
        rw [hU]
        exact ssubset_of_subset_of_ne hBU hBne
      rcases subset_or_subset_of_ssubset_union hR.laminar hA hA' hBR hAA' hBs with h | h
      · exact (Subset.antisymm h hAB) ▸ hB
      · exact absurd (h (hAB hy)) (disjoint_left.1 hAA' hy)
    · have hxA : x₀ ∈ Aᶜ := mem_compl.2 fun h => hxU (hAU.subset h)
      have hBB₀ : B = B₀ := heq B hB B₀ hB₀ x₀ (hAB hxA) hxB₀
      subst hBB₀
      exfalso
      have : U ⊆ A := by
        intro y hy
        by_contra hyA
        exact mem_compl.1 hy (hAB (mem_compl.2 hyA))
      exact not_subset_of_ssubset hAU this
  have hAP := key A A' hA hA' hAA' hU
  have hA'P := key A' A hA' hA hAA'.symm ((union_comm _ _).trans hU)
  refine ⟨U, hUR, hUu, hUc, hxU, ?_⟩
  rw [hch, hU_def, compl_compl]
  ext B
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hB
    obtain ⟨y, hy⟩ := hnonempty B hB
    by_cases hyB₀ : y ∈ B₀
    · exact Or.inl (heq B hB B₀ hB₀ y hy hyB₀)
    · have hyU : y ∈ A ∪ A' := by rw [hU]; exact mem_compl.2 hyB₀
      rcases mem_union.1 hyU with h | h
      · exact Or.inr (Or.inl (heq B hB A hAP y hy h))
      · exact Or.inr (Or.inr (heq B hB A' hA'P y hy h))
  · rintro (rfl | rfl | rfl)
    · exact hB₀
    · exact hAP
    · exact hA'P

/-! ### The statements proved -/

/-- **The search space of the placement step.** For a binary rooted tree `R` on `C` and `i ∉ C`,
the binary trees on `insert i C` all of whose nodes are nodes of placements of `i` are exactly the
placements. The proof of Theorem 3 of Zhang, Mirarab 2022 uses this without stating it. -/
theorem isNodeTree_placementNodes_iff {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} {i : X} (hR : IsBinaryClusterTree 𝒞 C R) (hi : i ∉ C)
    (P : Finset (Finset X)) :
    IsNodeTree (placementNodes R i) (insert i C) P ↔ P ∈ placements R i := by
  have hR' := isBinaryClusterTree_univ hR
  have hL : insert i C = C ∪ {i} := (union_singleton_eq_insert (i := i) C).symm
  constructor
  · intro h
    obtain ⟨v, hT⟩ := IsNodeTree.isTableTree_placeTable hR' hi h
    rw [hL] at hT
    exact mem_placements_of_isTableTree hR' hi
      (fun t ht => (placeTable_isSome_iff R C i t).1 ht) hT
  · intro hP
    obtain ⟨v, hT⟩ := isTableTree_of_mem_placements hR' hi
      (fun t ht => (placeTable_isSome_iff R C i t).2 ht) hP
    rw [← hL] at hT
    exact IsTableTree.isNodeTree hT fun n hn => mem_biUnion.2 ⟨P, hP, hn⟩

/-- **Correctness of the recursion over allowed nodes** (`wastral:dp:correct`): when `C` has a
binary tree with nodes in `𝒩`, backtracking returns one, and it maximizes `treeWeight` (the sum of
the tripartition weights of the nodes) among them. -/
theorem nodeTrace_spec (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) {C : Finset X}
    (h : ∃ R, IsNodeTree 𝒩 C R) :
    IsNodeTree 𝒩 C (nodeTrace w 𝒩 C) ∧
      ∀ R, IsNodeTree 𝒩 C R → treeWeight w R ≤ treeWeight w (nodeTrace w 𝒩 C) := by
  obtain ⟨R₀, hR₀⟩ := h
  have hne : nodeValue w 𝒩 C ≠ ⊥ := by
    intro hb
    have := hR₀.coe_treeWeight_le w
    rw [hb, le_bot_iff] at this
    exact WithBot.coe_ne_bot this
  obtain ⟨hT, hval⟩ := nodeTrace_spec_of_ne_bot w 𝒩 hne
  refine ⟨hT, fun R hR => ?_⟩
  have := hR.coe_treeWeight_le w
  rw [hval] at this
  exact_mod_cast this

/-- **Theorem 3** of Zhang, Mirarab 2022 (`wastral:thm:3`), for any quartet weights: the output of
`Place` is a placement of largest score. -/
theorem theorem3 : Theorem3 X := by
  intro w 𝒞 C R i hR hi
  have hne : ∃ P, IsNodeTree (placementNodes R i) (insert i C) P :=
    ⟨place R C i, (isNodeTree_placementNodes_iff hR hi _).2 (mem_image.2 ⟨C, hR.self_mem, rfl⟩)⟩
  obtain ⟨hT, hmax⟩ := nodeTrace_spec (restrictWeight (insert i C) w) (placementNodes R i) hne
  refine ⟨(isNodeTree_placementNodes_iff hR hi _).1 hT, fun P hP => ?_⟩
  have hP' := (isNodeTree_placementNodes_iff hR hi P).2 hP
  have h1 := two_mul_quartetSupport_restrictWeight w hP'.isBinaryClusterTree
  have h2 := two_mul_quartetSupport_restrictWeight w hT.isBinaryClusterTree
  have h3 := hmax P hP'
  unfold placeBest
  linarith

/-- **Correctness of the final dynamic program** of Zhang, Mirarab 2022 (`wastral:dp`), for any
quartet weights: the dynamic program of the main text ("each internal node of the output is
constrained to be in at least one of the `r` greedy trees"), over the nodes of the greedy trees
rooted at a taxon `x₀`. Algorithm S2, line 9, runs it over the tables that each round collects,
whose domains contain these nodes. -/
theorem dynamicProgram : DynamicProgram X := by
  intro w x₀ r T hr hT
  have hunr : ∀ {T' : Finset (Finset X)}, IsBinaryTree T' → IsUnrootedTree T' :=
    fun ⟨H, hH, he, _⟩ => ⟨H, hH, he⟩
  by_cases hX : Fintype.card X < 2
  · have huniv : (univ : Finset X) = {x₀} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_univ x₀, fun y _ => ?_⟩
      exact Fintype.card_le_one_iff.1 (by omega) y x₀
    have hne : ∃ R, IsNodeTree (finalNodes x₀ T) univ R := ⟨{{x₀}}, by rw [huniv]; exact .leaf x₀⟩
    obtain ⟨hTr, -⟩ := nodeTrace_spec w (finalNodes x₀ T) hne
    have hbin := hTr.isBinaryClusterTree.isBinaryTree_unroot
    have hempty : finalTree w x₀ T = ∅ := TreeMetric.eq_empty_of_card_lt_two hX (hunr hbin)
    refine ⟨hbin, fun P hP => ?_, fun T' hT' _ => ?_⟩
    · exfalso
      rw [hempty] at hP
      obtain ⟨B, hB⟩ := card_pos.1 (by have := hP.three_le; omega : 0 < P.card)
      exact absurd (hP.mem B hB) (notMem_empty B)
    · rw [TreeMetric.eq_empty_of_card_lt_two hX (hunr hT'), hempty]
  rw [not_lt] at hX
  have hsplit : ∀ {T' : Finset (Finset X)}, IsBinaryTree T' → IsSplitFamily T' :=
    fun h => (hunr h).isSplitFamily hX
  set 𝒩 := finalNodes x₀ T with h𝒩
  have hsub₀ : rootedNodes (rootedAt (T ⟨0, hr⟩) x₀) ⊆ 𝒩 :=
    fun n hn => mem_biUnion.2 ⟨⟨0, hr⟩, mem_univ _, hn⟩
  have hne : ∃ R, IsNodeTree 𝒩 univ R :=
    ⟨_, (IsBinaryClusterTree.isNodeTree_rootedNodes
      (isBinaryClusterTree_rootedAt (hT ⟨0, hr⟩) hX x₀)).mono hsub₀⟩
  obtain ⟨hTr, hmax⟩ := nodeTrace_spec w 𝒩 hne
  set Rf := nodeTrace w 𝒩 univ with hRf_def
  have hRf := hTr.isBinaryClusterTree
  have hft : finalTree w x₀ T = unroot Rf := rfl
  rw [hft]
  refine ⟨hRf.isBinaryTree_unroot, fun P hP => ?_, fun T' hT' hN => ?_⟩
  · -- each vertex of the output is a vertex of a greedy tree
    have hroot : childClusters Rf univ = {{x₀}, {x₀}ᶜ} := by
      obtain ⟨B, hB, D, hD, hBD, hBDu⟩ := IsBinaryClusterTree.exists_split hRf univ hRf.self_mem
        (by rw [card_univ]; exact hX)
      have hch := childClusters_eq_pair_of_laminar hRf.laminar hRf.nonempty hB hD hBD
      rw [hBDu] at hch
      have hBn : (univ, B) ∈ 𝒩 :=
        hTr.mem_of_mem_childClusters univ hRf.self_mem B (by rw [hch]; simp)
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 hBn
      obtain ⟨-, hBj⟩ := mem_rootedNodes.1 hj
      rw [childClusters_rootedAt_univ (hsplit (hT j)), mem_insert, mem_singleton] at hBj
      have hD' : D = Bᶜ := by
        rw [compl_eq_univ_sdiff, ← hBDu, union_sdiff_cancel_left hBD]
      rw [hch, hD']
      rcases hBj with rfl | rfl
      · rfl
      · rw [compl_compl, pair_comm]
    obtain ⟨U, hUR, hUu, hUc, hxU, rfl⟩ :=
      eq_insert_childClusters_of_isVertexPartition hRf hroot hP
    obtain ⟨A, hA, A', hA', hAA', hU⟩ := IsBinaryClusterTree.exists_split hRf U hUR hUc
    have hch := childClusters_eq_pair_of_laminar hRf.laminar hRf.nonempty hA hA' hAA'
    rw [hU] at hch
    have hAn : (U, A) ∈ 𝒩 := hTr.mem_of_mem_childClusters U hUR A (by rw [hch]; simp)
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hAn
    obtain ⟨hUj, hAj⟩ := mem_rootedNodes.1 hj
    refine ⟨j, ?_⟩
    have hHj := isBinaryClusterTree_rootedAt (hT j) hX x₀
    have hVP := hHj.isHierarchy.isVertexPartition_insert_compl hUj hUu hUc
    rw [unroot_rootedAt (hsplit (hT j))] at hVP
    obtain ⟨B, hB, D, hD, hBD, hBDU⟩ := IsBinaryClusterTree.exists_split hHj U hUj hUc
    have hchj := childClusters_eq_pair_of_laminar hHj.laminar hHj.nonempty hB hD hBD
    rw [hBDU] at hchj
    have hA'eq : A' = U \ A := by rw [← hU, union_sdiff_cancel_left hAA']
    have heq : childClusters (rootedAt (T j) x₀) U = childClusters Rf U := by
      rw [hchj, hch]
      rw [hchj, mem_insert, mem_singleton] at hAj
      rcases hAj with rfl | rfl
      · rw [hA'eq, ← hBDU, union_sdiff_cancel_left hBD]
      · rw [hA'eq, ← hBDU, union_sdiff_cancel_right hBD, pair_comm]
    rwa [heq] at hVP
  · -- optimality among the binary trees whose vertices are vertices of the greedy trees
    have hH' := isBinaryClusterTree_rootedAt hT' hX x₀
    have hsub' : rootedNodes (rootedAt T' x₀) ⊆ 𝒩 := by
      rintro ⟨U, A⟩ hn
      obtain ⟨hU, hA⟩ := mem_rootedNodes.1 hn
      by_cases hUu : U = univ
      · subst hUu
        rw [childClusters_rootedAt_univ (hsplit hT')] at hA
        exact mem_biUnion.2 ⟨⟨0, hr⟩, mem_univ _, mem_rootedNodes.2 ⟨mem_rootedAt.2 (Or.inl rfl),
          by rw [childClusters_rootedAt_univ (hsplit (hT _))]; exact hA⟩⟩
      have hUc : 2 ≤ U.card := by
        by_contra hc
        have h1 : U.card = 1 := by
          have := card_pos.2 (hH'.nonempty U hU)
          omega
        obtain ⟨x, rfl⟩ := card_eq_one.1 h1
        rw [childClusters_singleton_eq_empty hH'.nonempty] at hA
        simp at hA
      have hxU : x₀ ∉ U := by
        rcases mem_rootedAt.1 hU with h | h | ⟨-, h⟩
        · exact absurd h hUu
        · rw [h, card_singleton] at hUc
          omega
        · exact h
      have hVP := hH'.isHierarchy.isVertexPartition_insert_compl hU hUu hUc
      rw [unroot_rootedAt (hsplit hT')] at hVP
      obtain ⟨B, hB, D, hD, hBD, hBDU⟩ := IsBinaryClusterTree.exists_split hH' U hU hUc
      have hch := childClusters_eq_pair_of_laminar hH'.laminar hH'.nonempty hB hD hBD
      rw [hBDU] at hch
      rw [hch] at hVP hA
      obtain ⟨j, hj⟩ := hN _ hVP
      have hSj := hsplit (hT j)
      have hBj := hj.mem B (by simp)
      have hDj := hj.mem D (by simp)
      have hUj : U ∈ T j := by
        rw [← compl_compl U]
        exact hSj.compl_mem _ (hj.mem _ (by simp))
      have hBU : B ⊆ U := by rw [← hBDU]; exact subset_union_left
      have hDU : D ⊆ U := by rw [← hBDU]; exact subset_union_right
      have hmem : ∀ {V}, V ∈ T j → V ⊆ U → V ∈ rootedAt (T j) x₀ := fun hV hVU =>
        mem_rootedAt.2 (Or.inr (Or.inr ⟨hV, fun h => hxU (hVU h)⟩))
      have hchj := (rootedAt_isHierarchy hSj x₀).childClusters_eq_pair (hmem hBj hBU)
        (hmem hDj hDU) hBD hBDU
      exact mem_biUnion.2 ⟨j, mem_univ _,
        mem_rootedNodes.2 ⟨hmem hUj Subset.rfl, by rw [hchj]; exact hA⟩⟩
    have hN' : IsNodeTree 𝒩 univ (rootedAt T' x₀) :=
      (IsBinaryClusterTree.isNodeTree_rootedNodes hH').mono hsub'
    have h1 := hmax _ hN'
    have h2 := hH'.two_mul_quartetSupport w
    rw [unroot_rootedAt (hsplit hT')] at h2
    have h3 := hRf.two_mul_quartetSupport w
    linarith

end PhyloAstral
