module

public import PhyloAstral.Dominance
public import PhyloAstral.External.SayyariMirarab2016.LocalPP
public import PhyloAstral.ForMathlib.Probability.Distributions.Beta
public import PhyloAstral.NodeDP
public import PhyloAstral.Placement

/-! # What the papers on ASTRAL and the methods built on it share

The definitions and results that two or more papers on ASTRAL and the methods built on its search
use, and that the other papers on species tree estimation do not:

* `PhyloAstral.Placement`: the placement of a species above a node of a rooted binary tree, and
  the quartet weights restricted to the species placed so far;
* `PhyloAstral.Dominance`: the dominance of a tree's quartet trees, under which the tree is the
  unique optimum of the weighted quartet score;
* `PhyloAstral.NodeDP`: the dynamic program over rooted nodes of wASTRAL and ASTRAL-Pro 2, the
  optimal placement (Theorem 3 of Zhang, Mirarab 2022) and the final dynamic program;
* `PhyloAstral.External.SayyariMirarab2016.LocalPP`: the local posterior probability of a branch
  (Sayyari, Mirarab 2016, Theorem 1);
* `PhyloAstral.ForMathlib.Probability.Distributions.Beta`: Euler's integral for the beta function.

ASTRAL's dynamic program over allowed clusters, trees, quartets and the multispecies coalescent are
in the root library `Phylogenetics`.

Every module of this library is under `PhyloAstral/`, and imports only Mathlib, `Phylogenetics`,
`PhyloSpeciesTree` and this library. Its declarations are in Mathlib's namespaces for general
mathematics (`PhyloAstral/ForMathlib/`), in `External.<Src>` for the results of a cited source
(`PhyloAstral/External/<Src>/`), and otherwise in the namespace `PhyloAstral` or in the root's
namespaces. -/
