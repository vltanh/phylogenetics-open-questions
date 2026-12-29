# An exact global conic formulation for BHV medians

**Result classification: Claimed.** This draft claims a full-scope exact-method answer to `kupczok2008.2`. The pinned Lean build, all 45 original Comparator targets and the full development axiom audit pass. Independent publication-priority review remains pending. [STATUS.md](STATUS.md) states the original question and the exact limits of the claim.

For arbitrary finite BHV samples on one leaf set and nonnegative weights, the paper constructs one polynomial-size mixed-integer second-order cone program. It simultaneously chooses the median and compatible orthant paths to every observation. Coordinate clipping restricts all variables to the finite input box; the classical support-geodesic theorem bounds each path by `d + 1` legs. Binary split masks replace explicit enumeration of the ambient tree topologies. The program attains exactly the global median objective.

For rational input, the paper gives a finite exact algebraic algorithm using real quantifier elimination, root isolation, and algebraic sampling. This is a theoretical exact backend, not a claim that a floating-point optimizer returns an exact answer. Polynomial formulation size does not imply polynomial running time.

The earlier orthant-book result is retained as a special-case acceleration: one spine SOCP and at most one further page SOCP, with arbitrary normal dimension, weights, atoms, and exact certificates.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean sources](lean/BookMedian) with **45 aligned targets and 15 numbered results**, including the original book results.
- [Independent Palomar Challenge](lean/palomar/BookMedian/Challenge.lean), [complete Solution replay](lean/palomar/BookMedian/Solution.lean), comparator, and v0.4 metadata.
- [Global model and certificate code](checks/median_misocp.py), [exact nonbook primal witness](checks/nonbook-upper.json), and [exact global dual witness](checks/nonbook-dual.json).
- [Source and novelty audit](docs/SOURCE_AUDIT.md), [review record](docs/REVIEW.md), [statement map](docs/proof-map.json), and [submission instructions](SUBMISSION.md).
- [Deterministic submission archive](submission/book-median-palomar.zip), with a full source manifest and SHA-256 checksum.

## What is verified

The main targeted check is a five-leaf instance whose input incompatibility graph is a four-vertex path, outside the old book support condition. Rational paths give objective **10**. A balanced axis dual has the same value and passes all eight compatible-support checks. Together they certify the exact global optimum and rule out every objective below 10 without a floating-point solver.

The numerical MISOCP implementation produces candidates; a separate rational replay certifies their path feasibility and upper objective bound. Exact polynomial NRA threshold queries can provide a global lower bound when the backend returns a definite result. A recorded nonbook NRA query timed out; that is a runtime limitation, and its exact optimum is instead certified by the rational dual. The independent book checks are retained.

The pinned project builds. All **45 original target signatures** pass independent Comparator checks with both the **Lean** and **NanoDa** kernels. A transitive audit of all **571 development declarations**, including the independent full replay, finds only `propext`, `Classical.choice`, and `Quot.sound`. The Challenge has 45 intentional placeholders; proof development and Solution have none. See `checks/VERIFICATION.md` for source scope, repairs and evidence. No Palomar submission or acceptance is claimed.

## Formal boundary

The global library defines the intrinsic distance as the infimum of lengths of actual compatible-orthant polygonal walks. It proves clipping, exact conic lifting, compact attainment, global median and threshold equivalences, and primal–dual certificates. The classical Owen–Provan support-completeness theorem is the explicit `ShortGeodesics` hypothesis; its BHV specialization supplies `L = d + 1`. Real quantifier elimination and algebraic sampling are cited standard algorithms, not implemented in Lean. The book-specific metric quotient and standard BHV identification remain cited background.

## Run

From this directory, install `checks/requirements.txt` into an appropriate Python environment, then run:

```bash
python checks/verify_general.py
python checks/exact_verify.py
python checks/static_audit.py
python checks/package.py --check
```

Replay the exact nonbook optimum using only the standard library:

```bash
python checks/median_misocp.py dual checks/example-nonbook-exact.json \
  --certificate checks/nonbook-upper.json \
  --dual-certificate checks/nonbook-dual.json
```

Construct and solve a numerical global model:

```bash
python checks/median_misocp.py solve checks/example-general.json \
  --certificate "$HOME/.local/state/agent-scratch/bhv-median-upper.json"
```

The default numerical backend is ECOS_BB, with an explicit node budget. Other installed MISOCP backends can be selected with `--solver`. Numerical solver status is never treated as an exact global certificate.

Run an exact rational threshold query:

```bash
python checks/median_misocp.py threshold checks/example-tripod.json \
  --q 3 --strict --timeout-ms 15000 --smt2 "$HOME/.local/state/agent-scratch/bhv-median-threshold.smt2"
```

Without `--timeout-ms`, the threshold backend has no user-imposed time limit. `unknown` supplies no lower bound. The optional balanced-axis certificate replay may enumerate compatible input-axis subsets; this can be exponential and is separate from constructing the polynomial-size global model.

The author attribution follows the project reference layout. The proof, code, and manuscript were prepared by OpenAI ChatGPT at the maintainer’s direction; no human line-by-line review or endorsement is implied.
