# When ASTRAL-DISCO and ASTRAL-Pro fail under duplication, loss and incomplete lineage sorting

[Question](../../../questions/disco.1.json) · [Draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Source notes](docs/SOURCES.md)

A resolved ultrametric DLCoal model with branch-specific population sizes makes both quartet objectives inconsistent. With the historical root and conservative paralogy tags the mean score favors AC over the true AB quartet. With uniform choice among all minimum-cost root edges the mean favors AD over AB. The same model gives a strict error for the internal-edge and starting-edge conventions of DISCO. A positive duplication interval gives ASTRAL-DISCO consistency on each fixed tree with positive internal coalescent lengths and at each finite loss rate.

The counterexamples assume exact gene trees, positive duplication and loss rates, short positive interior edges and heterogeneous population widths. The scores group ASTRAL-Pro quartets by anchor LCA and count ASTRAL-DISCO fragments separately. Minimum-cost rooting uses overlap tags. Correct oracle tagging uses paralogy across the children as in Parsons et al. Equal population widths remain outside the negative result.

## Example

Use `((A,B),(C,D))` with terminal lengths one, interior lengths `λ³`, duplication rate `0 < λ ≤ 10⁻⁷` and loss rate `λ⁴`. The terminal pair coalescence rates in A, B, C, D order are `1/10, 4, 1, 20`. The full expected advantage of the indicated rival exceeds `λ²/30000`. Section 5 treats deterministic edge orders with random presentation separately. The positive region holds with fixed internal coalescent lengths.

## Verification

Lean checks the small-duplication margin and sample bounds, the ranked-history selection example, exact root and vote tables for both scores, tie probabilities through the ambiguity counts and coefficient formula, geometric moment and tail bounds, and strict wrong-score inequalities from the coupling estimates. The manuscript supplies the genealogy construction, identification of its laws, score interpretation, shape symmetries, conditional coupling steps and candidate inclusion.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/minroots.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

With TreeSwift available, `python3 checks/minroots.py --disco /path/to/disco.py` runs the input-edge cases through the [pinned source](https://github.com/JSdoubleL/DISCO/blob/e22ded463331fa3c9dac01ed9416fce9755045b5/disco.py). The script checks its digest before loading the module.

[Lean guide](lean/README.md) · [Challenge](lean/palomar/DiscoSmallDuplication/Challenge.lean) · [Solution](lean/palomar/DiscoSmallDuplication/Solution.lean) · [Lean source archive](palomar-disco-small-duplication.tar.gz)
