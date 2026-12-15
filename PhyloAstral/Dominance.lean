module

public import Phylogenetics.Tree.Detach

/-!
# Dominant quartet trees, and the unique optimum

The methods built on ASTRAL score an unrooted tree `T` by the total weight of the quartet trees it
displays, `Phylogenetics.quartetSupport w T`, for weights `w` computed from their input (gene trees,
sites of an alignment, ...). When every quartet tree of a binary tree `S` has a larger weight than
the two other quartet trees on its four species, `S` is the only binary tree of largest score. This
is the argument of Mirarab et al. 2014, Theorem 2, for the gene-tree counts, here for any weights;
the consistency theorems of the ASTRAL family end with it.

* `Dominates w S`: every quartet tree of `S` has a larger weight than both alternatives on its four
  species (condition (6) of Theorem 4 of Zhang, Mirarab 2022, wASTRAL);
* `quartetSupport_lt_of_dominates`: under dominance, every other binary tree has a smaller score;
* `isWQCOptimal_iff_of_dominates`: under dominance, the binary trees of largest score are exactly
  `S`.

## Sources

From lean4-aster (`Aster/Framework/Objective.lean`, in the namespace `Aster`), on the root's
`Phylogenetics.IsBinaryTree.eq_of_forall_displays` (lean4-astral). lean4-wastral states the
condition as `Condition6` (`Wastral/Score/Condition6.lean`), lean4-astral-multi and lean4-astral the
inequality for their weights (`quartetSupport_lt_of_margin`, `Astral.score_lt_of_margin`).
<https://github.com/formal-phylogenetics>.

## References

* S. Mirarab, R. Reaz, M. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
  coalescent-based species tree estimation*, Bioinformatics 30 (2014) i541–i548, Theorem 2.
* C. Zhang, S. Mirarab, *Weighting by gene tree uncertainty improves accuracy of quartet-based
  species trees*, Mol. Biol. Evol. 39 (2022), msac215, Theorem 4.
-/

@[expose] public noncomputable section

namespace PhyloAstral

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Every quartet tree of `S` has a larger weight than both alternatives on its four species: the
condition under which `S` is the unique optimum (Zhang, Mirarab 2022, wASTRAL, condition (6) of
Theorem 4). -/
def Dominates (w : QuartetTree X → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ s, Displays S s → ∀ r ∈ s.alternatives, w r < w s

/-- **The unique maximum.** If every quartet tree of the binary tree `S` dominates its alternatives,
`S` has a larger score than every other binary tree. The argument of Mirarab et al. 2014,
Theorem 2: on each set of four species, the quartet tree of `S` has the largest weight, and a binary
tree other than `S` misses one of them (`Phylogenetics.IsBinaryTree.eq_of_forall_displays`). -/
theorem quartetSupport_lt_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hne : T ≠ S) : quartetSupport w T < quartetSupport w S := by
  have hUs := hS.isUnrootedTree
  have hU := hT.isUnrootedTree
  let star : QuartetTree X → QuartetTree X := fun q => (hS.exists_displays q.card_taxa).choose
  have hstar : ∀ q, star q ∈ treesOn q.taxa ∧ Displays S (star q) := fun q =>
    (hS.exists_displays q.card_taxa).choose_spec
  have hle : ∀ q, Displays T q → w q ≤ w (star q) := fun q _ => by
    by_cases h : q = star q
    · rw [← h]
    · exact (hm (star q) (hstar q).2 q (QuartetTree.mem_alternatives.2
        ⟨(mem_treesOn.1 (hstar q).1).symm, h⟩)).le
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q, Displays T q ∧ ¬ Displays S q := by
    by_contra hno
    push Not at hno
    exact hne (hT.eq_of_forall_displays hS hno)
  have hq₀s : q₀ ≠ star q₀ := fun h => hq₀' (h ▸ (hstar q₀).2)
  unfold quartetSupport
  rw [← sum_filter, ← sum_filter]
  calc ∑ q ∈ univ.filter (fun q => Displays T q), w q
      < ∑ q ∈ univ.filter (fun q => Displays T q), w (star q) := by
        refine sum_lt_sum (fun q hq => hle q (mem_filter.1 hq).2)
          ⟨q₀, mem_filter.2 ⟨mem_univ _, hq₀⟩, ?_⟩
        exact hm (star q₀) (hstar q₀).2 q₀ (QuartetTree.mem_alternatives.2
          ⟨(mem_treesOn.1 (hstar q₀).1).symm, hq₀s⟩)
    _ = ∑ q ∈ univ.filter (fun q => Displays S q), w q := by
        refine sum_bij (fun q _ => star q) (fun q _ => mem_filter.2 ⟨mem_univ _, (hstar q).2⟩)
          (fun q hq q' hq' h => ?_) (fun q' hq' => ?_) (fun _ _ => rfl)
        · have ht : q.taxa = q'.taxa := by
            rw [← mem_treesOn.1 (hstar q).1, ← mem_treesOn.1 (hstar q').1, h]
          exact hU.displays_unique (mem_filter.1 hq).2 (mem_filter.1 hq').2 ht
        · obtain ⟨q, hq, hdq⟩ := hT.exists_displays q'.card_taxa
          refine ⟨q, mem_filter.2 ⟨mem_univ _, hdq⟩, ?_⟩
          have ht : (star q).taxa = q'.taxa := by
            rw [mem_treesOn.1 (hstar q).1, mem_treesOn.1 hq]
          exact hUs.displays_unique (hstar q).2 (mem_filter.1 hq').2 ht

/-- Under dominance, the binary trees of largest score are exactly `S`. -/
theorem isWQCOptimal_iff_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) (T : Finset (Finset X)) :
    IsWQCOptimal w T ↔ T = S := by
  constructor
  · rintro ⟨hT, hle⟩
    by_contra hne
    exact absurd (hle S hS) (not_le.2 (quartetSupport_lt_of_dominates hS hm hT hne))
  · rintro rfl
    refine ⟨hS, fun T' hT' => ?_⟩
    by_cases h : T' = T
    · rw [h]
    · exact (quartetSupport_lt_of_dominates hS hm hT' h).le

end PhyloAstral
