# Exact uniform sampling of unranked tree-child networks

**Catalogue question: `bienvenu2022.1`. Mathematical result: Claimed. Formalization: Partial coverage with kernel-checked Lean proofs.**

This package turns the published Chang–Fuchs–Liu–Wallner–Yu word recurrence and constant-fibre encoding into an exact sampler for every number of leaves and reticulations. It covers binary networks and, more generally, every fixed reticulation indegree `d >= 2`.

For fixed `d`, preprocessing through `n` leaves and `k` reticulations takes `O(n²(k+1))` integer operations and cells. After that, a sample takes `O(n²)` operations and is returned as an actual adjacency-list DAG. No MCMC or floating-point probability is used. The implementation includes inverse word ranking, graph encoding/decoding, an exact graph invariant, and uniform or rational-activity sampling when the reticulation count varies.

## What was already known

The counting recurrence and word–decorated-network bijection are published in [Chang et al. (2024), Theorem 3.4 and Proposition 3.7](https://doi.org/10.1016/j.aam.2024.102704). Those results already imply the existence of a uniform sampler by the standard recursive method. This package claims the explicit algorithm, complexity, decoder and implementation, **not a new counting identity or a newly discovered bijection**. [Cardona, Ribas and Pons (2024)](https://doi.org/10.1007/s11538-023-01239-z) provide injective exhaustive generation. The original [Bienvenu–Lambert–Steel paper](https://doi.org/10.1002/rsa.21048) samples ranked networks and asks about the unranked class.

## Use

```sh
python src/uniform_tc.py 10 --reticulations 4 --seed 1
python src/uniform_tc.py 10 --indegree 3 --samples 5 --seed 1
python src/uniform_tc.py 5 --counts
python checks/verify.py
```

Omit `--reticulations` to sample uniformly across every allowed reticulation count. Output JSON gives the planted root, directed edges, and leaf-node-to-taxon map. A seed selects reproducible pseudorandom draws; omitting it uses the operating system's random source. The exact distribution theorem assumes unbiased bounded-integer draws.

From Python, `Counts(n, d, cap)` supports `sample(k)`, `sample_any(a,b)` for topology weight `(a/b)^k`, `networks(k)`, and inverse `rank`/`unrank`. Integer `2^k` weights correct the differing code multiplicities across `k`.

## Deliverables and verification

- `docs/paper.tex` and `docs/paper.pdf`: mathematical draft, including the full direct decoder argument and explicit prior-work credit.
- `src/uniform_tc.py`: exact counting and sampling implementation.
- `checks/verify.py` and `checks/verification.json`: reproducible independent checks.
- `lean/`: finite unranking/probability proof draft and independent Palomar targets.
- `PROOF_SCOPE.md`, `PRIOR_WORK.md`, `SELECTION.md`, `STATUS.md`: exact scope, source and repository audits, and unresolved work.
- [Submission package](palomar-submission.zip), [submission instructions](SUBMISSION.md),
  [independent review](REVIEW.md), and [source hashes](SHA256SUMS).

The checks cover 10,202 literal word ranks; all 80,337 codes in small exhaustive families; 68,655 graph classes with exact fibre sizes; 993 inverse graph encodings; 28 independently enumerated raw DAG classes; five published count rows; and larger cases through 50 leaves and indegree 11.

The mathematical algorithm answers the original sampling request. All ten targets passed the pinned build, axiom audit and default Lean Comparator. NanoDa remains pending. The published graph/word correspondence is a named mathematical foundation, not a newly assumed theorem; its full adjacency-list refinement is outside the Lean targets. This limitation is stated in both the paper and `PROOF_SCOPE.md`. No external Palomar submission or human peer review is claimed.
