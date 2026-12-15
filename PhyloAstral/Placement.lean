module

public import Phylogenetics.Tree.AstralDP
public import Phylogenetics.Tree.Splits

/-!
# The placement of a taxon on a rooted binary tree

The searches built on ASTRAL grow a species tree by adding the species one at a time, each above a
node of the tree on the species placed so far, at a place of largest score (Zhang, Mirarab 2022,
Supplementary Algorithm S1, which ASTRAL-Pro 2, ASTER and CASTER use). A rooted tree is given by its
clusters, `R : Finset (Finset X)` with `Phylogenetics.IsBinaryClusterTree 𝒞 C R` for a binary tree
on the species `C`; a node is a cluster, the root is `C`, and placing a species above the root makes
a new root.

* `place R U i`, `mem_place`: `R` with the species `i` placed on the edge above its node `U`: a new
  node `insert i U` with children `U` and `{i}`, and `i` added to every cluster containing `U`;
* `placements R i`: the placements of `i` on `R`, one above each node;
* `IsBinaryClusterTree.place`, `IsBinaryClusterTree.place_self`,
  `IsBinaryClusterTree.of_mem_placements`: placing a new species on a binary tree on `C`, with
  clusters in any `𝒞`, gives a binary tree on `insert i C`;
* `restrictWeight C w`, `restrictWeight_univ`: the quartet weights `w` restricted to the quartet
  trees on the species `C`, with which Algorithm S1 scores a tree on the species placed so far;
* `two_mul_quartetSupport_restrictWeight`: for a binary tree on `C` and the weights restricted to
  `C`, twice the quartet score is the sum of the weights of the nodes (`Phylogenetics.treeWeight`).

## Sources

`place`, `placements` and `restrictWeight` from lean4-wastral (`Wastral/Algorithm/Place.lean`,
`Wastral/Algorithm/DP.lean`), with the definitions that lean4-aster (`Aster/Search/Placement.lean`)
and lean4-astral-pro2 (`AstralPro2/External/ZhangMirarab2022/Defs.lean`) give them;
`IsBinaryClusterTree.place`, `IsBinaryClusterTree.place_self`,
`IsBinaryClusterTree.of_mem_placements` and the lemmas on the clusters of a placement from
lean4-astral-pro2 (`AstralPro2/Search/Greedy.lean`, where `place_self` is
`isBinaryClusterTree_place_root`), which proves them for clusters in any `𝒞`, after lean4-wastral
(`Wastral/Algorithm/NaivePlacement.lean`) and lean4-aster; `restrictWeight_univ` from
lean4-astral-pro2 (`AstralPro2/Score/Weights.lean`) and lean4-caster (`search_restrictWeight_univ`);
`two_mul_quartetSupport_restrictWeight` from lean4-wastral (`Wastral/Algorithm/DP.lean`).
<https://github.com/formal-phylogenetics>.

## References

* C. Zhang, S. Mirarab, *Weighting by gene tree uncertainty improves accuracy of quartet-based
  species trees*, Mol. Biol. Evol. 39 (2022), msac215, Supplementary Algorithm S1.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace PhyloAstral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Placements -/

/-- The tree `R` with the species `i` placed above its node `U`: the clusters containing `U` gain
`i`, and `U` and `{i}` are the children of the new node `insert i U`. -/
def place (R : Finset (Finset X)) (U : Finset X) (i : X) : Finset (Finset X) :=
  insert {i} (insert U (R.image fun V => if U ⊆ V then insert i V else V))

/-- The placements `𝒮` of the species `i` on `R`, one above each node. -/
def placements (R : Finset (Finset X)) (i : X) : Finset (Finset (Finset X)) :=
  R.image fun U => place R U i

omit [Fintype X] in
/-- The clusters of the tree with `i` placed above `U`. -/
theorem mem_place {R : Finset (Finset X)} {U E : Finset X} {i : X} :
    E ∈ place R U i ↔ E = {i} ∨ E = U ∨ ∃ V ∈ R, (if U ⊆ V then insert i V else V) = E := by
  simp [place]

omit [Fintype X] in
/-- Placing `i` above `U` leaves the clusters that do not contain `U` unchanged. -/
theorem image_place_of_forall_not_subset {U : Finset X} {i : X} {S : Finset (Finset X)}
    (h : ∀ V ∈ S, ¬ U ⊆ V) : S.image (fun V => if U ⊆ V then insert i V else V) = S := by
  ext W
  simp only [mem_image]
  constructor
  · rintro ⟨V, hV, rfl⟩
    rw [ite_eq_right (h V hV)]
    exact hV
  · intro hW
    exact ⟨W, hW, ite_eq_right (h W hW)⟩

omit [Fintype X] in
/-- Placing `i` above the root `C` of a tree `R` on `C` gives the tree with children `{i}` and `C`,
the latter with the subtree `R`. -/
theorem place_root {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) (i : X) :
    place R C i = insert ({i} ∪ C) ({{i}} ∪ R) := by
  ext W
  simp only [place, mem_insert, mem_union, mem_singleton, mem_image]
  constructor
  · rintro (rfl | rfl | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hR.self_mem)
    · by_cases hCV : C ⊆ V
      · rw [ite_eq_left hCV, subset_antisymm (hR.subset V hV) hCV, insert_eq]
        exact Or.inl rfl
      · rw [ite_eq_right hCV]
        exact Or.inr (Or.inr hV)
  · rintro (rfl | rfl | hW)
    · exact Or.inr (Or.inr ⟨C, hR.self_mem, by rw [ite_eq_left (Subset.refl C), insert_eq]⟩)
    · exact Or.inl rfl
    · by_cases hWC : W = C
      · exact Or.inr (Or.inl hWC)
      · exact Or.inr (Or.inr
          ⟨W, hW, ite_eq_right fun h => hWC (subset_antisymm (hR.subset W hW) h)⟩)

/-- Placing `i ∉ C` above the root of a binary tree on `C` gives a binary tree on `insert i C`. -/
theorem _root_.Phylogenetics.IsBinaryClusterTree.place_self {𝒞 : Finset (Finset X)}
    {C : Finset X} {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) :
    IsBinaryClusterTree univ (insert i C) (PhyloAstral.place R C i) := by
  have h := IsBinaryClusterTree.node (mem_univ {i}) (mem_univ C) (disjoint_singleton_left.2 hi)
    (IsBinaryClusterTree.leaf i) (hR.mono (subset_univ 𝒞))
  rwa [← place_root hR, ← insert_eq i C] at h

omit [Fintype X] in
/-- Placing `i` above a node `U` of the left subtree `RA` of a tree: the node `insert i A`, with the
placement of `i` on `RA`, and `B`, with `RB`, are the children of the root. -/
theorem place_node_left {𝒞 : Finset (Finset X)} {A B : Finset X} {RA RB : Finset (Finset X)}
    (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B)
    {U : Finset X} (hU : U ∈ RA) (i : X) :
    place (insert (A ∪ B) (RA ∪ RB)) U i = insert (insert i A ∪ B) (place RA U i ∪ RB) := by
  have hUA := hRA.subset U hU
  obtain ⟨x, hx⟩ := hRA.nonempty U hU
  have hRB' : ∀ V ∈ RB, ¬ U ⊆ V := fun V hV hUV =>
    disjoint_left.1 hAB (hUA hx) (hRB.subset V hV (hUV hx))
  simp only [place, image_insert, image_union, image_place_of_forall_not_subset hRB',
    ite_eq_left (hUA.trans subset_union_left), insert_union]
  ext W
  simp only [mem_insert, mem_union]
  tauto

omit [Fintype X] in
/-- Placing `i` above a node `U` of the right subtree `RB` of a tree: the node `A`, with `RA`, and
`insert i B`, with the placement of `i` on `RB`, are the children of the root. -/
theorem place_node_right {𝒞 : Finset (Finset X)} {A B : Finset X} {RA RB : Finset (Finset X)}
    (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B)
    {U : Finset X} (hU : U ∈ RB) (i : X) :
    place (insert (A ∪ B) (RA ∪ RB)) U i = insert (A ∪ insert i B) (RA ∪ place RB U i) := by
  have hUB := hRB.subset U hU
  obtain ⟨x, hx⟩ := hRB.nonempty U hU
  have hRA' : ∀ V ∈ RA, ¬ U ⊆ V := fun V hV hUV =>
    disjoint_left.1 hAB (hRA.subset V hV (hUV hx)) (hUB hx)
  simp only [place, image_insert, image_union, image_place_of_forall_not_subset hRA',
    ite_eq_left (hUB.trans subset_union_right), union_insert]
  ext W
  simp only [mem_insert, mem_union]
  tauto

/-- **Placement keeps a tree binary.** A placement of `i ∉ C` above a node of a binary tree on `C`
is a binary tree on `insert i C`. -/
theorem _root_.Phylogenetics.IsBinaryClusterTree.place {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) {U : Finset X}
    (hU : U ∈ R) : IsBinaryClusterTree univ (insert i C) (PhyloAstral.place R U i) := by
  induction hR generalizing U with
  | leaf x =>
    rw [mem_singleton] at hU
    subst hU
    exact (IsBinaryClusterTree.leaf (𝒞 := 𝒞) x).place_self hi
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    rcases mem_insert.1 hU with rfl | hU
    · exact (IsBinaryClusterTree.node hA hB hAB hRA hRB).place_self hi
    · have hiA : i ∉ A := fun h => hi (mem_union_left _ h)
      have hiB : i ∉ B := fun h => hi (mem_union_right _ h)
      rcases mem_union.1 hU with hU | hU
      · rw [place_node_left hRA hRB hAB hU, ← insert_union]
        exact .node (mem_univ _) (mem_univ _) (disjoint_insert_left.2 ⟨hiB, hAB⟩)
          (ihA hiA hU) (hRB.mono (subset_univ 𝒞))
      · rw [place_node_right hRA hRB hAB hU, ← union_insert]
        exact .node (mem_univ _) (mem_univ _) (disjoint_insert_right.2 ⟨hiA, hAB⟩)
          (hRA.mono (subset_univ 𝒞)) (ihB hiB hU)

/-- The placements of `i ∉ C` on a binary tree on `C` are binary trees on `insert i C`. -/
theorem _root_.Phylogenetics.IsBinaryClusterTree.of_mem_placements {𝒞 : Finset (Finset X)}
    {C : Finset X} {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C)
    {P : Finset (Finset X)} (hP : P ∈ placements R i) :
    IsBinaryClusterTree univ (insert i C) P := by
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hP
  exact hR.place hi hU

/-! ### Weights restricted to the species placed so far -/

/-- The weights `w` restricted to the quartet trees on the species `C`: Algorithm S1 scores a tree
on the species placed so far by the quartets on them. -/
def restrictWeight (C : Finset X) (w : QuartetTree X → ℝ) (s : QuartetTree X) : ℝ :=
  if s.taxa ⊆ C then w s else 0

/-- On all the species the restriction changes nothing. -/
theorem restrictWeight_univ (w : QuartetTree X → ℝ) : restrictWeight univ w = w := by
  funext s
  simp [restrictWeight]

/-- Every nonempty set of taxa carries a binary cluster tree. -/
private theorem exists_isBinaryClusterTree {S : Finset X} (hS : S.Nonempty) :
    ∃ R, IsBinaryClusterTree univ S R := by
  refine Finset.Nonempty.cons_induction (fun a => ⟨_, .leaf a⟩) (fun a s ha hs ih => ?_) hS
  · obtain ⟨R, hR⟩ := ih
    have h := IsBinaryClusterTree.node (mem_univ {a}) (mem_univ s)
      (disjoint_singleton_left.2 ha) (.leaf a) hR
    rw [cons_eq_insert, insert_eq]
    exact ⟨_, h⟩

omit [Fintype X] in
/-- A quartet tree anchored at a tripartition has a taxon in its first part. -/
private theorem IsAnchoredAt.exists_mem_left {A B C : Finset X} {s : QuartetTree X}
    (h : IsAnchoredAt A B C s) : ∃ x ∈ s.taxa, x ∈ A := by
  rcases h with ⟨a, ha, b, -, hm, -⟩ | ⟨b, -, c, -, -, hsub⟩ | ⟨c, -, a, ha, hm, -⟩
  · exact ⟨a, s.subset_taxa hm (by simp), ha⟩
  · have hc : (s.taxa \ {b, c}).Nonempty := by
      rw [← card_pos]
      have h1 := s.card_taxa
      have h2 : ({b, c} : Finset X).card ≤ 2 := card_le_two
      have := le_card_sdiff ({b, c} : Finset X) s.taxa
      omega
    obtain ⟨x, hx⟩ := hc
    exact ⟨x, (mem_sdiff.1 hx).1, hsub hx⟩
  · exact ⟨a, s.subset_taxa hm (by simp), ha⟩

/-- The anchor identity for a rooted binary tree on `L` and the weights restricted to `L`: twice
the quartet score is the sum of the weights of the nodes. -/
theorem two_mul_quartetSupport_restrictWeight (w : QuartetTree X → ℝ) {L : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree univ L R) :
    2 * quartetSupport (restrictWeight L w) R = treeWeight (restrictWeight L w) R := by
  by_cases hL : L = univ
  · subst hL
    rw [← quartetSupport_unroot]
    exact hR.two_mul_quartetSupport _
  have hLc : (Lᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h
    exact hL h
  obtain ⟨R', hR'⟩ := exists_isBinaryClusterTree hLc
  have hH := IsBinaryClusterTree.node (mem_univ L) (mem_univ Lᶜ) disjoint_compl_right hR hR'
  have h2 := IsBinaryClusterTree.treeWeight_node (restrictWeight L w) hR hR' disjoint_compl_right
  rw [union_compl] at hH h2
  have h1 := hH.two_mul_quartetSupport (restrictWeight L w)
  rw [quartetSupport_unroot, h2, compl_univ, tripartitionWeight_empty] at h1
  have hR'0 : treeWeight (restrictWeight L w) R' = 0 := by
    refine sum_eq_zero fun U hU => sum_eq_zero fun s _ => ite_eq_right_iff.2 fun hs => ?_
    obtain ⟨A, hA, B, -, -, hAB⟩ := hs
    obtain ⟨x, hx, hxA⟩ := IsAnchoredAt.exists_mem_left hAB
    have hxL : x ∉ L := by
      have := hR'.subset U hU ((mem_childClusters.1 hA).2.1.subset hxA)
      simpa using this
    exact ite_eq_right fun h => hxL (h hx)
  have hqs : quartetSupport (restrictWeight L w) (insert univ (R ∪ R')) =
      quartetSupport (restrictWeight L w) R := by
    unfold quartetSupport
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.taxa ⊆ L
    · congr 1
      apply propext
      constructor
      · rintro ⟨A, hA, hAs⟩
        rcases mem_insert.1 hA with rfl | hA
        · have h1 := s.card_of_mem hAs
          rw [univ_inter, s.card_taxa] at h1
          omega
        rcases mem_union.1 hA with hA | hA
        · exact ⟨A, hA, hAs⟩
        · have : A ∩ s.taxa = ∅ := by
            refine eq_empty_of_forall_notMem fun x hx => ?_
            have := hR'.subset A hA (mem_inter.1 hx).1
            exact mem_compl.1 this (hs (mem_inter.1 hx).2)
          have h1 := s.card_of_mem hAs
          rw [this, card_empty] at h1
          omega
      · rintro ⟨A, hA, hAs⟩
        exact ⟨A, mem_insert_of_mem (mem_union_left _ hA), hAs⟩
    · simp [restrictWeight, hs]
  rw [hqs, hR'0, add_zero, add_zero] at h1
  exact h1

end PhyloAstral
