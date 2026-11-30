# Sharp finite errors and joint limits for Fitch reconstruction on ultrametric combs

**Question:** `zhang2010.1`, Zhang, Shen, Yang and Li (2010), Section 5, p. 1773.

**Status:** proposed precise resolution for the original binary-comb contraction model, with a broader characterization of temporal combs. Lean proofs are source-reviewed drafts and have **not been compiled**.

## Result

For an `N`-leaf comb retaining its binary resolution while its internal evolutionary edges contract to zero, put `x = exp(-λh)` and `k = ceil(N/2)`. Its exact Fitch root accuracy is

\[
A_N(x)=\frac12+\frac{2x}{3+x^2}\left(1-\left(\frac{1-x^2}{4}\right)^k\right).
\]

The source's proposed coefficient `4/3` requires **both leaf number and height to tend to infinity**. At a fixed leaf number the coefficient is `(4/3)(1-4^(-k))`. The finite error is exactly

\[
\left(\frac12+\frac{2x}{3}\right)-A_N(x)
=\frac{2x\{x^2+3((1-x^2)/4)^k\}}{3(3+x^2)}
\le\frac{2x^3}{9}+\frac{2x}{3}4^{-k}.
\]

The general theorem covers every sequence of ultrametric comb timing profiles. After dividing the bias by the total root-to-leaf correlation, the coefficient tends to `4/3` **if and only if every fixed selected level below the root eventually exists and its remaining height above the leaves tends to infinity**. Explicit geometric weighted bounds certify the error. The package also classifies fixed-height timing extrema, handles positive-duration speciation bursts uniformly in leaf number, and gives exact counterexamples to identifying binary Fitch with parsimony on an actual star or another binary resolution.

## What is new, and what was already known

The general comb recurrence, its expanded product formula, and a `4/3` upper bound are already in [Zhang et al. (2010), Eq. (19)–(22)](https://doi.org/10.1007/s11538-010-9505-8). They are rederived from the finite-state model and fully credited. The contribution is the precise joint-limit answer, exact correction and equality cases, and necessary-and-sufficient saturation criterion for arbitrary temporal comb sequences. This does not resolve general non-comb convergence (`zhang2010.2`) or higher-state reconstruction. A targeted literature search is recorded in [source-audit.md](docs/source-audit.md); exhaustive historical priority is not certified.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex): five pages with proofs and a theorem-to-Lean table.
- [Lean source](lean/CombFitch/Main.lean): literal Fitch-state convolution, symmetric edge transitions, finite formulas, sharp bounds, and a full epsilon proof of the limit criterion.
- [Independent Challenge](lean/palomar/CombFitch/Challenge.lean) and [Solution](lean/palomar/CombFitch/Solution.lean): **22 targets**, with **63** library theorem drafts replayed in the independent namespace.
- [Comparator configuration](lean/palomar/CombFitch/comparator.json), [v0.4 metadata](lean/palomar/CombFitch/formalization.yaml), pinned Lean/Mathlib and audit commands.
- [Exact independent checks](checks/verify.py), [results](checks/verification-results.json), [verification report](docs/verification.md), and [submission manifest](submission/manifest.json).
- [Palomar submission archive](submission/zhang2010.1-palomar.zip), containing this self-contained question directory.

## Checks performed

| Check | Result |
|---|---:|
| Direct binary-leaf enumeration against the contracted-comb formula | 60 rational cases, 1–10 leaves |
| Full internal-and-leaf state enumeration against general-comb factorization | 340 rational timing profiles, 1–4 internal nodes |
| Defect, coordinate and finite-prefix inequalities | 3,906 correlation lists |
| Exact extrema comparisons and equality cases | 5,704 comparisons |
| Actual-star and balanced-resolution differences | 10 comparisons |
| Independent copied definitions, target signatures and exact proof replay | Pass |
| Metadata against official v0.4 schema | Pass |

**Not run:** Lean compilation, kernel axiom inspection, Comparator or NanoDa. The code has no proof holes or new axiom declarations in the library or Solution; the Challenge's 22 holes are intentional. Source review and exact finite checks do not establish successful elaboration. No Palomar submission or acceptance, and no independent human review, is claimed.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/build_package.py
```

To regenerate the paper, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in `docs/`. Regenerate the Challenge/Solution with `python lean/scripts/sync_palomar.py` after changing library sources. The independent `FitchState` inductive type prevents silently identifying two differently declared types: Solution therefore replays every proof in the copied namespace.

Commands supplied for a later formal validation run, **not executed here**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CombFitch/comparator.json
```

The submission project path is `zhang2010.1-comb-star-limits/lean`. The archive is prepared for a submission workflow; it has not been submitted. The project uses the requested `fischer2025-perfect.3-fixing-taxon-extremum` layout.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the draft and artifacts; a separate agent reviewed the mathematical argument, checked the recurrence independently, and reviewed proof sources. Apache-2.0; see [LICENSE](LICENSE).
