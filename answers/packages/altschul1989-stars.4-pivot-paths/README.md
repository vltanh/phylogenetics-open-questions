# Do circular and ordinary simplex take the same pivots?

**Partial · altschul1989-stars.4.** For the alignment problem of Altschul and Lipman, a Charnes–Cooper normalization produces an ordinary LP with the same sequence of simplex basis indices from a matched feasible start. This holds for least-index and largest-decrease entering rules with identical leaving ties, including degenerate pivots. Pivot counts therefore agree in distribution under every matched instance law. The expected time under an independently chosen ordinary-LP ensemble still depends on the two input laws, the pivot rule and implementation costs. [Original question](https://doi.org/10.1137/0149012) · [Paper](docs/paper.pdf)

The normalized matrix has entries 0 and ±1. Tardos's theorem consequently gives a separate strongly polynomial arithmetic algorithm for rational inputs. The manuscript distinguishes it from the average simplex result of Adler, Megiddo and Todd. [Charnes and Cooper](https://doi.org/10.1002/nav.3800090303) · [Tardos](https://doi.org/10.1287/opre.34.2.250) · [Original average-case model](https://theory.stanford.edu/~megiddo/pdf/adlertodd.pdf)

## Verification

**AI reviewed and Lean verified within the following scope.** Constraint normalization, objective derivatives, positive endpoints, ratio tests including zero steps, pricing order and finite weighted sums. The basis correspondence and coupling of full pivot paths are manuscript arguments.

An independent rational solver compares basis systems and the improving ratio tests. The build uses the pinned Mathlib manifest. The Challenge holds the shared definitions and theorem statements with intentional proof placeholders. The library and Solution use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Run these commands from the package directory.

```sh
python3 checks/pivots.py
cd lean
python3 scripts/sync_challenge_defs.py --check
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
```

[Solution](lean/palomar/PivotPaths/Solution.lean) · [Comparator configuration](lean/palomar/PivotPaths/comparator.json) · [Metadata](lean/palomar/PivotPaths/formalization.yaml) · [Credits](docs/CREDITS.md)

Comparator and NanoDa require separate execution.
