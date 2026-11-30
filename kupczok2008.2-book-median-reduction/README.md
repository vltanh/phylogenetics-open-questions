# Weighted medians in orthant books

**Result classification: Partial.** The original general question `kupczok2008.2` is not solved. See [STATUS.md](STATUS.md) for the exact question, established scope and remaining gap.

**Question:** `kupczok2008.2` — find a closed formula, or a method avoiding a search over the whole BHV tree space, for a geodesic median.

**Result:** an exact reduction to **one spine SOCP and at most one page SOCP**, for a Euclidean common face with any number of pairwise incompatible normal orthants. Normal dimensions may exceed one. The proof includes arbitrary positive weights, zero weights, observations on the common face, atoms at the spine optimizer, exact conic dual witnesses, and a strict-gap uniqueness certificate.

**Formal verification:** the Lean draft has been source-reviewed but **not compiled, elaborated, kernel-checked, or run through the comparator**, as requested. “Exact” describes the mathematical conic reduction and symbolic certificates, not floating-point solver output. The archive is prepared for submission as an uncompiled draft; it is not a claim of completed Palomar verification.

## Main theorem

At a spine optimizer `x0`, let `r_i = sqrt(||x0 − x_i||² + ||y_i||²)`, with terms involving `1/r_i` omitted when `r_i = 0`. Define:

- `a`: total weight of observations exactly at `(x0,0)`;
- `g = Σ (w_i/r_i)(x0 − x_i)`;
- `P_j = Σ_{k_i=j}(w_i/r_i)y_i`;
- `A_j = Σ_{k_i=j}(w_i/r_i)||y_i||`, `A = Σ A_j`;
- `b_j = A − A_j − ||P_j||` and `η = sqrt(a² − ||g||²)`.

Spine optimality is exactly `||g|| ≤ a`. Page `j` improves the spine objective exactly when `b_j < −η`. At most one page does so, since `||P_j|| ≤ A_j` and any improving page must have `A_j > A/2`. If no page improves, the spine point is a global median. Otherwise solving the one selected page gives a global median, and all full-book medians lie there.

The actual distance formula is proved through raw-data norm bounds, without a hidden directional-derivative or global-optimality premise. The page problem has `d + m + 1 + N` real variables and `N + 1` Lorentz-cone constraints. Explicit primal/dual equality is an exact optimality certificate. All-zero weights give the constant-zero objective and need no optimization.

## Global BHV class

The observed split union must decompose into a compatible common block `S` and branch blocks `E_j`, each internally compatible, with complete incompatibility between different branch blocks. The induced coordinate complex is `R_+^|S| × wedge_j R_+^|E_j|`. Botte's published no-unused-split result places every positive-total-weight BHV median in that complex. This is a global support class, not merely a tangent or local approximation.

The geometric application cites BHV's metric facts and Botte's deletion theorem. Lean proves the explicit-distance model, positive-part clipping, arbitrary domain restrictions, and an abstract contraction transfer; it does not construct BHV or formalize the split-compatibility identification. Differing page dimensions use zero-padding **and coordinate restrictions in the selected page program**; positive-part clipping alone is not used to remove padded coordinates.

## Files

| Path | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Seven-page manuscript, proofs, scope, and literature |
| [docs/proof-map.json](docs/proof-map.json) | All ten numbered results mapped to 21 public Lean declarations |
| [docs/SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md) | Original source, close predecessors, duplicate audit, novelty limits |
| [docs/REVIEW.md](docs/REVIEW.md) | Source-review findings and formalization boundary |
| [lean/BookMedian](lean/BookMedian) | Seven proof modules, no proof placeholders |
| [lean/palomar/BookMedian](lean/palomar/BookMedian) | Independent Challenge, full proof replay Solution, comparator and v0.4 metadata |
| [checks/book_median.py](checks/book_median.py) | Practical Clarabel cone construction and numerical reduction |
| [checks/exact_verify.py](checks/exact_verify.py) | Independent exact rational/radical certificate checker |
| [checks/verification.json](checks/verification.json) | Deterministic numerical and symbolic results |
| [SUBMISSION.md](SUBMISSION.md) | Package contents and remaining formal validation steps |

## Reproduce the executable checks

```bash
python -m pip install -r checks/requirements.txt
python checks/exact_verify.py
python checks/verify.py
python checks/book_median.py checks/example.json
python lean/scripts/sync_palomar.py --check
python checks/static_audit.py
python checks/package.py --check
```

The numerical suite checked 1,200 raw loss bounds and 120 random books, including atoms, zero weights, signed normals, and unobserved pages. The largest objective discrepancy against solving every page was `6.5191e-10`; the reduction used 164 SOCP calls against 633 reference calls. This is a correctness experiment, not a timing benchmark.

Exact certificates include optima `54/5` and `295/4`, the latter with two-dimensional noncollinear normal data; a nonsmooth threshold with nonzero tangential gradient; strict-atom uniqueness; a continuum of medians at equality; all-zero weights; and two rejected tampered dual witnesses. Floating-point results remain explicitly marked uncertified.

## Lean and packaging

The layout and dependencies follow `fischer2025-perfect.3-fixing-taxon-extremum`: Lean `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. `scripts/sync_palomar.py` generates an independent Challenge and a complete Mathlib-only Solution replay in its namespace. It does not alias library proofs across a separately declared `Sample` type. The static audit checks byte-for-byte replay, theorem signatures, intentional Challenge holes, imports, and metadata.

A later checker can run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`, then the configured comparator. These steps were deliberately not run here. Source review and executable examples do not establish that Lean elaboration succeeds.

The manuscript and formalization were written by OpenAI ChatGPT at the user's direction, with an independent coordinating-agent review. No human line-by-line review, source-author endorsement, or formal service acceptance is claimed.
