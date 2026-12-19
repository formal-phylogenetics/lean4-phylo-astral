# Changelog

## 0.1.1

`PhyloAstral.Tripartition` (`PhyloAstral.NodeDP`), a tripartition of the species as the triple of its
parts, which indexes the tables of `Place`, is public, so that the repositories that use the dynamic
program over rooted nodes (lean4-wastral, lean4-astral-pro2) can name it. No other declaration or
statement changed.

Requires lean4-phylogenetics 0.9.0 (`20f36114cc17a2e4a40c12185693c7ceef19c1ce`), lean4-phylo-species-tree
(`6be69a39744ff9ba30fc134e18789378dd3ad454`) and Mathlib `v4.37.0-rc1`.

## 0.1.0

What the papers on ASTRAL and the methods built on it share, from their repositories, each module
acknowledging its sources:

| Module | Declarations | From |
| --- | --- | --- |
| `PhyloAstral.Placement` | `place`, `placements`, `restrictWeight`, `mem_place`, `two_mul_quartetSupport_restrictWeight` | lean4-wastral (`Wastral.place`, `Wastral.placements`, `Wastral.restrictWeight`, `Wastral.mem_place`, `Wastral.two_mul_quartetSupport_restrictWeight`); lean4-aster (`Aster.place`); lean4-astral-pro2 (`External.ZhangMirarab2022.place`, `placements`, `restrictWeight`) |
| `PhyloAstral.Placement` | `Phylogenetics.IsBinaryClusterTree.place`, `place_self`, `of_mem_placements`, `place_root`, `place_node_left`, `place_node_right`, `image_place_of_forall_not_subset` | lean4-astral-pro2 (`AstralPro2.IsBinaryClusterTree.place`, `isBinaryClusterTree_place_root`, `AstralPro2.IsBinaryClusterTree.of_mem_placements` and the lemmas of the same names), for clusters in any `𝒞`; lean4-aster (`Phylogenetics.IsBinaryClusterTree.place`); lean4-wastral (`isBinaryClusterTree_place_insert`, `isBinaryClusterTree_place_self`) |
| `PhyloAstral.Placement` | `restrictWeight_univ` | lean4-astral-pro2 (`AstralPro2.restrictWeight_univ`); lean4-caster (`search_restrictWeight_univ`) |
| `PhyloAstral.Dominance` | `Dominates`, `quartetSupport_lt_of_dominates`, `isWQCOptimal_iff_of_dominates` | lean4-aster (`Aster.Dominates` and the theorems of the same names); lean4-wastral (`Wastral.Condition6`) |
| `PhyloAstral.NodeDP` | `rootedNodes`, `IsNodeTree`, `nodeSplits`, `nodeValue`, `nodeOptimalSplits`, `nodeTrace`, `placementNodes`, `placeBest`, `finalNodes`, `finalTree`, `NodesIn`, `Theorem3`, `DynamicProgram`, `theorem3`, `dynamicProgram`, `nodeTrace_spec`, `isNodeTree_placementNodes_iff` and their lemmas | lean4-wastral (`Wastral.AstralPro2.*`, and the tables and the search space of `Place` as private steps); lean4-astral-pro2 (`External.ZhangMirarab2022.*`) |
| `PhyloAstral.External.SayyariMirarab2016.LocalPP` | `External.SayyariMirarab2016.incBetaReg`, `incBetaReg_eq_betaMeasure`, `localPPh`, `localPP`, `localPP_eq_div`; the posterior of Lemmas 1 and 2 (`multinomialCoeff`, `likelihood`, `prior`, `posterior`) and Theorem 1 (`integral_likelihood_mul_prior`, `posterior_eq_localPP`) | lean4-wastral (`Wastral.incBetaReg`, `Wastral.incBetaReg_eq_betaMeasure`, `Wastral.localPP`); lean4-astral-pro (`AstralPro.localPPh`, `AstralPro.localPP`); Theorem 1 new |
| `PhyloAstral.ForMathlib.Probability.Distributions.Beta` | `ProbabilityTheory.intervalIntegrable_rpow_mul_one_sub_rpow`, `ProbabilityTheory.beta_eq_integral` | new, after Mathlib's proof of `ProbabilityTheory.lintegral_betaPDF_eq_one` |

Requires lean4-phylogenetics 0.9.0 (`20f36114cc17a2e4a40c12185693c7ceef19c1ce`), lean4-phylo-species-tree
(`6be69a39744ff9ba30fc134e18789378dd3ad454`) and Mathlib `v4.37.0-rc1`.
