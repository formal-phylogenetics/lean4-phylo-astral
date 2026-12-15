# ASTRAL and the methods built on it, in Lean

[![CI](https://github.com/formal-phylogenetics/lean4-phylo-astral/actions/workflows/ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-phylo-astral/actions/workflows/ci.yml)

The Lean library `PhyloAstral`: what the papers on ASTRAL and the methods built on it share, and the
other papers on species tree estimation do not. ASTRAL finds the species tree that agrees with the
most quartet trees of the gene trees, by a dynamic program over allowed clusters; its successors
weight the quartets, place the species one at a time, handle gene families, score sites of an
alignment, and give each branch a local posterior probability.

This repository is a library of the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics), under the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), whose
catalog lists the papers of this family in its families
[Quartet inference](https://github.com/formal-phylogenetics/lean4-phylo-species-tree#1-quartet-inference),
[Direct sequence-based inference](https://github.com/formal-phylogenetics/lean4-phylo-species-tree#3-direct-sequence-based-inference),
[Duplication, loss, transfer and paralogy](https://github.com/formal-phylogenetics/lean4-phylo-species-tree#5-duplication-loss-transfer-and-paralogy)
and
[Rooting, branch lengths, support and general methods](https://github.com/formal-phylogenetics/lean4-phylo-species-tree#6-rooting-branch-lengths-support-and-general-methods).
Each paper has a repository of its own, which requires this library once it uses it:
[lean4-astral](https://github.com/formal-phylogenetics/lean4-astral),
[lean4-astral-multi](https://github.com/formal-phylogenetics/lean4-astral-multi),
[lean4-wastral](https://github.com/formal-phylogenetics/lean4-wastral),
[lean4-aster](https://github.com/formal-phylogenetics/lean4-aster),
[lean4-caster](https://github.com/formal-phylogenetics/lean4-caster),
[lean4-astral-pro](https://github.com/formal-phylogenetics/lean4-astral-pro) and
[lean4-astral-pro2](https://github.com/formal-phylogenetics/lean4-astral-pro2) do. The library has
the placement of a taxon on a rooted binary tree, the dominance of a tree's quartet trees and the
unique optimum it gives, the dynamic program over rooted nodes of wASTRAL and ASTRAL-Pro 2 with
Theorem 3 of Zhang, Mirarab 2022, and the local posterior probability of a branch of Sayyari,
Mirarab 2016, whose paper has no repository yet
([`PhyloAstral/External/SayyariMirarab2016/`](PhyloAstral/External/SayyariMirarab2016/README.md));
its [README](PhyloAstral/README.md) lists the modules and the papers that use each. ASTRAL's
dynamic program over allowed clusters is in the root library `Phylogenetics`, since papers of other
hubs use it.

The collection's
[conventions](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/main/docs/CONVENTIONS.md) and
[workflow](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/main/docs/WORKFLOW.md)
are in the root. Each paper is formalized with the
[formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill: its results are proved
by the paper's own arguments, and an audit reports its errors and gaps.

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloSpeciesTree
lake env lean scripts/Audit.lean
```

Lean and Mathlib `v4.37.0-rc1`. [`lakefile.toml`](lakefile.toml) requires lean4-phylogenetics and
lean4-phylo-species-tree at the commits of the train. The audit,
[`scripts/Audit.lean`](scripts/Audit.lean), checks that every declaration of this library and of the
libraries it requires uses only Lean's standard axioms; `python3 scripts/gen_audit.py` writes its
`import all` lines. CI builds the library, runs the audit and checks the Markdown tables.
[`CHANGELOG.md`](CHANGELOG.md) lists the versions.

## Credits

- Maintainer: The-Anh Vu-Le, who chose the papers and decided the libraries' boundaries and the
  layout.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`, Anthropic), in Claude Code. The code comes
  from the repositories of the papers that use it, which each module's docstring names; each
  paper's repository credits its own.
- Review: no person has reviewed the proofs; Lean's kernel checks them.

## License

Apache-2.0: [LICENSE](LICENSE).
