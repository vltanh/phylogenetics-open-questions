# Exact free-endpoint PCA in two-dimensional open books

**Result classification: Partial.** The original general question `feragen2013.2` is not solved. See [STATUS.md](STATUS.md) for the exact question, established scope and remaining gap.

**Question:** `feragen2013.2` — find a geodesic segment minimizing the sum of squared projection distances, with both endpoints free (Feragen et al., 2013, §3.2, equation (2)).

**Result:** a complete finite algebraic algorithm for every finite weighted sample in `R × Spider_k`, for any finite `k ≥ 2`. This is a partial answer for a broad branching model, not a solution in arbitrary BHV tree space.

For each distinct ordered page pair, the exact metric projection formula produces closed regimes. Within a regime, the loss is quadratic in the intercept. Its best intercept is either `B(s)/A(s)` or an affine regime boundary. The remaining univariate rational branches have guard degree at most 3 and stationary-polynomial degree at most 6. Guard roots, stationary roots, a feasible sample for constant branches, and explicit horizontal/vertical candidates contain a global optimum. A separate compactness proof establishes attainment. Projected parameters recover finite endpoints.

The scope includes arbitrary nonnegative weights, empty and all-zero-weight samples, spine observations, unused pages, coincident boundaries, arrangement vertices, zero stationary polynomials, and horizontal/vertical limit orientations. The algorithm returns one optimizer; it does not assume uniqueness. For rational inputs, an optimal objective and both endpoints can be chosen in a single real algebraic extension of degree at most six, as explained from the candidate formulas in the paper.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex): eight pages, ten numbered results.
- [Lean proof modules](lean/BookPCA/): the raw book metric, actual projections, attainment, concrete regime/branch equivalence, finite root coverage, and finite global optimum.
- [Statement map](docs/proof-map.json): 35 aligned public theorem declarations.
- [Source and novelty audit](docs/SOURCE_AUDIT.md) and [review record](docs/REVIEW.md).
- [Palomar handoff](SUBMISSION.md), independent Challenge, full independent Solution replay, Comparator configuration, v0.4 metadata, and deterministic submission archive.
- [Exact solver](checks/book_pca.py), [regression checks](checks/verify.py), [recorded results](checks/verification.json), and [example certificate](checks/example-certificate.json).

**Formal status:** source-reviewed, **uncompiled** Lean draft. No Lean build, elaboration, kernel axiom audit, or Comparator run was performed. The proof library and Solution have no intentional proof holes; the Challenge has 35 intentional statement holes. Static equality of statements and full proof replay is checked, and the metadata describes this status explicitly.

## Run the exact solver

From this directory:

```bash
python checks/book_pca.py checks/example.json --certificate checks/example-certificate.json
python checks/book_pca.py checks/example.json --exhaustive-regimes
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/static_audit.py
python checks/package.py --check
```

The default solver uses rational affine-arrangement cells to prune regimes. `--exhaustive-regimes` follows the full finite regime family used in Lean. Both use exact real-root isolation and comparison. `--numeric` instead uses floating roots and is explicitly uncertified. The exact implementation uses SymPy 1.14.0, including its internal rational root-interval API; dependency versions are recorded in `checks/requirements.txt`. Exact refinement has no fixed iteration cap; a user may interrupt a long computation.

Input heights and weights must be nonnegative, page labels are integers, and at least two pages must be declared. Rational strings such as `"3/2"` avoid floating conversion. An empty sample is accepted when its pages are declared. The example returns value `7`, pages `(0,1)`, slope `1`, intercept `0`, and endpoints `(-3/2,3/2,page 1)` and `(2,2,page 0)`.

The selected-candidate certificate records exact polynomials, isolating intervals and guard signs. Global optimality comes from the complete enumeration theorem and solver execution; that local record alone is not a proof that all competitors were enumerated.

## Tree-space boundary

The spine coordinate is real. A BHV common-edge coordinate has a lower bound, and a book line may leave a prescribed chart. A recovered segment contained in an isometrically identified chart is optimal among chart-constrained segments. No ambient BHV containment theorem is claimed. Higher-dimensional spines, arbitrary BHV data, and a complete classification of all tied optimizers remain outside this result.

The layout and Lean/Mathlib pin follow `fischer2025-perfect.3-fixing-taxon-extremum`. Authorship metadata follows the repository convention: The-Anh Vu-Le, with explicit AI assistance by OpenAI ChatGPT and no claim of cited-author endorsement or human line-by-line review.
