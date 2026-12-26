# Verification record

**Result: Claimed. All 71 Lean certificates compiled and passed the axiom audit.** The paper supplies the path-metric and analytic assembly for the original boundary question.

## Mathematical review

The original Example 3.2 and the related primary literature were checked against the exact catalogue question. The construction has `k+3` maximal unit cubes, maximum dimension `k+3`, a rational interior source, and a graph separating two actual geodesic itineraries. The field proof uses an actual recursively defined characteristic-zero rational-function/AdjoinRoot tower. It proves an essential height degree, rather than the degree of a possibly reducible elimination equation.

Review caught and corrected two geometric details: the forward radial fold must be capped at the endpoint radius to map the whole cube into the finite collar; and the reverse fold must switch cubes at `1/(1+r)` and recursively rescale the remaining normal radius. Both corrections appear in the paper, definitions, and exact path checks. The paper claims exact height degree and a lower bound on total degree, without asserting an unproved exact total-degree formula.

## Source audit

- Seven canonical modules and 71 theorem/lemma targets; no `sorry`, `admit` or new `axiom` in canonical proofs or Solution.
- Challenge and Solution import only Mathlib. Challenge copies all canonical definitions and has exactly one deliberate hole for each listed target. Solution is an exact namespace-adjusted replay.
- Explicit namespace/section nesting is checked in every module and both standalone files.
- Mathlib APIs were inspected in pinned source, including intermediate-field induction, minimal-polynomial divisibility/monic equality, rational-function finrank, power-basis traces, AdjoinRoot, integral closedness and polynomial degree formulas.
- The capped-fold absolute-value inequality was checked against `Mathlib/Algebra/Order/Group/MinMax.lean`; the final power lower bound was checked against pinned Lean core `Init/Data/Nat/Lemmas.lean`, with its `n` argument supplied by name.
- The pinned build required repairs to polynomial coefficient normalization, trace lemma names, the field tower instances, and several geometry tactics. All 71 target signatures match the original submission.
- `STATEMENT_MAP.md` distinguishes new formal certificates from the cited CAT(0), path-metric and analytic-germ interpretation. The size/degree wrapper is not mislabelled as an abstract metric-space theorem.

## Compiled proof checks

`lake build VistalDegree Palomar` passed with Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` recorded in the lockfile. The axiom audit of all 71 theorems in both the canonical library and the independent replay found only `propext`, `Quot.sound`, and `Classical.choice`. Sandboxed Lean Comparator replayed all 71 targets successfully using exported Challenge and Solution modules and the default Lean kernel. The temporary local replay configuration selected that kernel. The bundled configuration also enables NanoDa.

## Exact executable checks

`checks/verify.py` uses exact rational arithmetic and SymPy. It reconstructs 39 paths in the actual glued-cube coordinates, covering below/on/above boundary regimes at depths 0 through 12 (maximum cube dimension 15), and verifies 273 exact Euclidean segment-length identities and all cube bounds. It derives height degrees 2, 4, 8 for the first three resultant equations, compares the quartic with its independent direct formula, and checks that quartic's irreducibility. The all-depth proof is the field induction; these finite checks provide regression evidence only.

`checks/check_metadata.py` validates the included v0.4 schema, exact 71-target alignment, source status and comparator configuration. `checks/build_submission.py` creates a deterministic archive, validates every manifest hash and compares every archived file with its local source.

## PDF review

The refreshed PDF was built from the accompanying LaTeX source. Intermediate LaTeX files are kept outside the package.

## Reproduction

```sh
PYTHONDONTWRITEBYTECODE=1 python checks/generate_submission.py --check
PYTHONDONTWRITEBYTECODE=1 python checks/check_metadata.py
PYTHONDONTWRITEBYTECODE=1 python checks/verify.py
PYTHONDONTWRITEBYTECODE=1 python checks/build_submission.py
(cd lean && lake build VistalDegree Palomar)
```

The Python checks record the arithmetic regressions in `checks/results.json` and validate the target and archive manifests.
