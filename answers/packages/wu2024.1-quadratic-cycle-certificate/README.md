# Quadratic CF certificates for arbitrary cycle size

**Question `wu2024.1`: Partial. Result status: Claimed within the stated class.**

For every ordered cycle with at least five vertices and one sampled lineage
at each vertex, explicit equations of degree at most two and explicit
inequalities characterize the complete stochastic quartet-CF image. The
theorem allows every finite nonnegative path length, including zero lengths.

- A nonzero internal contrast gives a unique rational reconstruction of all
  observable parameters, independent of the chosen pivot.
- When all internal path edges have length zero, the complete inheritance
  fiber is the open interval `(a, 1-b)`. Every point has an explicit realization.
- A strictly positive normalized CF table can satisfy every invariant while
  violating stochastic feasibility; the package gives a concrete example.
- The exact checker uses O(k^4) arithmetic operations on the full input table,
  with O(k^2) contrast storage. Bit costs depend on rational input sizes.

Basic parameter identifiability and inverse formulas are already answered by
Allman–Baños–Garrote-Lopez–Rhodes (2024), and are explicitly credited. The
contribution claimed here is the uniform quadratic *complete image*
certificate with its full zero-length boundary treatment. This is not a claim
that these equations generate the complex vanishing ideal.

## Run the exact checker

```bash
python src/cycle_certificate.py checks/example_8_cycle.json
python checks/verify.py
python checks/source_check.py
python checks/package.py --verify
```

The JSON supplies `cycle_order` with the hybrid label first, and one row per
four-taxon subset in that order. Each `cf` triple is ordered `ab|cd, ac|bd,
ad|bc`; values are integers or exact rational strings. Floating-point input,
missing rows, duplicated rows and reordered quartet labels are rejected.
An accepted answer returns the inheritance probability and path-edge
survival parameters `z=exp(-t)`. In the collapsed case it also reports the
entire open inheritance interval and identifies its midpoint as a witness.

The cycle order is supplied. No efficient unknown-topology search or
finite-sample hypothesis-test calibration is claimed. Multiple sampled
lineages in a cycle block, inference inside attached clades, and the general
Wu–Solís-Lemus extension remain open.

## Deliverables and verification

- `docs/paper.tex` and `docs/paper.pdf`: complete draft and proof-to-source map.
- `lean/CycleCF/`: explicit CF map, actual observable equations and both
  directions of the image theorem, inverse/fiber proofs, and counterexample.
- `lean/palomar/CycleCF/`: **22** independent Challenge/Solution targets;
  Solution copies the complete proofs and definitions and imports only Mathlib.
- `src/`: exact rational certificate implementation.
- `checks/`: independent coalescent comparison, source/schema verification,
  example input, deterministic submission builder, official metadata schema.
- `docs/LITERATURE.md`, `docs/COVERAGE.md`, `REVIEW.md`, `SELECTION_AUDIT.md`:
  provenance, exact formal boundaries and remaining validation work.

Exact checks passed 1,073 parameter instances, 141,098 equation evaluations,
5,030 independently calculated coalescent quartet laws, 340 collapsed-fiber
witnesses, and 140 rejected normalized table mutations.

**Source-reviewed, uncompiled Lean draft.** No Lean compilation, kernel replay,
executed transitive axiom audit, Comparator/NanoDa execution, human specialist
review or external Palomar submission is claimed. See `SUBMISSION.md`.
