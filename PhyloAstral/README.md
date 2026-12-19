# What only the papers on ASTRAL and the methods built on it share

The library of this repository: what two or more papers on ASTRAL and the methods built on its
search use, and no other paper on species tree estimation does. What they share with the other
papers of their hub belongs in the library of the hub,
[`PhyloSpeciesTree`](https://github.com/formal-phylogenetics/lean4-phylo-species-tree/tree/main/PhyloSpeciesTree).
ASTRAL's dynamic program over allowed clusters, with its recursion for any weight of
tripartitions, trees and quartet trees, nearest neighbor interchanges, the star tree, the
multispecies coalescent and the timed coalescent are in the root library `Phylogenetics`.

| Module | Content | Used by |
| --- | --- | --- |
| `Placement` | The placement of a species above a node of a rooted binary tree (`place`, `placements`, `mem_place`), which keeps the tree binary (`Phylogenetics.IsBinaryClusterTree.place`, `place_self`, `of_mem_placements`); the quartet weights restricted to the species placed so far (`restrictWeight`, `restrictWeight_univ`), and the anchor identity for them (`two_mul_quartetSupport_restrictWeight`) | wASTRAL, ASTER, CASTER, ASTRAL-Pro 2 |
| `Dominance` | The dominance of a tree's quartet trees over their alternatives (`Dominates`), under which the tree has a larger score than every other binary tree (`quartetSupport_lt_of_dominates`) and is the only optimum (`isWQCOptimal_iff_of_dominates`) | ASTRAL, ASTRAL-multi, wASTRAL, ASTER |
| `NodeDP` | The dynamic program over rooted nodes of wASTRAL and ASTRAL-Pro 2 (`rootedNodes`, `IsNodeTree`, `nodeValue`, `nodeTrace`, `nodeTrace_spec`), the tripartitions that index the tables of the placement step (`Tripartition`), the output of the placement step (`placementNodes`, `placeBest`, `isNodeTree_placementNodes_iff`), the final dynamic program (`finalNodes`, `finalTree`, `NodesIn`), and their correctness for any quartet weights (`Theorem3`, `theorem3`, `DynamicProgram`, `dynamicProgram`): Theorem 3 of Zhang, Mirarab 2022 | wASTRAL, ASTRAL-Pro 2 |
| `External/SayyariMirarab2016/LocalPP` | The local posterior probability of a branch (`External.SayyariMirarab2016.localPP`), and Theorem 1 of Sayyari, Mirarab 2016, which derives it as a posterior probability (`posterior_eq_localPP`); its [README](External/SayyariMirarab2016/README.md) | ASTRAL-Pro, wASTRAL |
| `ForMathlib/Probability/Distributions/Beta` | Euler's integral for the beta function (`ProbabilityTheory.beta_eq_integral`) | `External/SayyariMirarab2016` |

`PhyloAstral` imports no paper: its [`lakefile.toml`](../lakefile.toml) requires only
`Phylogenetics` and `PhyloSpeciesTree`. Its declarations are in the namespace `PhyloAstral`, in the
root's namespace `Phylogenetics.IsBinaryClusterTree` (the lemmas on placements of binary trees), in
`External.SayyariMirarab2016`, and in Mathlib's `ProbabilityTheory`. Each module's docstring names
the repositories of the collection its code comes from.
