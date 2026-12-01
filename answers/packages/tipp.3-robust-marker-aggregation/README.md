# Robust aggregation of incomplete marker profiles

**Question:** [`tipp.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Nguyen et al. (2014), §5: combine
marker-specific abundance distributions more effectively than pooling reads.

**Result:** for exact positive population profiles, known supports, and known
positive detection efficiencies, robust aggregation has a sharp graph criterion.
Let `λ` be the minimum number of whole marker supports crossing any nontrivial
taxon cut. Every composition is recoverable under every pattern of at most `r`
arbitrary marker errors and `e` flagged marker erasures **iff `λ ≥ 2r + e + 1`**.
The threshold is necessary even if corrupted reports must be valid positive
conditional profiles. Distinct genes with equal supports count separately.

This is a **partial answer to the original broad question**. The exact-profile
model does not cover finite noisy counts, unknown efficiencies or supports,
zero-abundance taxa, and taxonomically coarsened classifications. It does not
claim a benchmarked improvement over TIPP or a complete solution of `tipp.3`.

## What is established

1. Known positive efficiencies cancel from corrected within-marker ratios.
2. The conditional-profile code's minimum Hamming distance is exactly `λ`.
   A ratio-level cut proves the lower bound; uniform versus two-level positive
   abundances attain every selected cut exactly.
3. The full error/erasure criterion follows from an explicit hybrid-report
   construction, including the case where erasures remove every disagreement.
4. A decoder takes the strict majority of products along `2r+1` marker-disjoint
   paths to a reference taxon, then normalizes the recovered ratios.
5. Standard integral max flow constructs the path certificates in
   `O(n(2r+1)(p+n+m))` graph operations, with `n` taxa, `m` markers, and
   `p = Σ|S_g|`. Rational arithmetic bit costs are separate.

The graph algorithm is an explicitly identified standard external dependency.
The Lean decoder theorem takes **actual path certificates** and proves their
complete recovery guarantee. It does not assume decoder correctness. The max-flow
implementation and its complexity analysis are not formalized in Lean.

## Paper and executable example

- [Five-page paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact-rational combiner](checks/aggregate.py), standard-library Python only.
- [Independent exact checks](checks/verify.py).

```sh
python3 checks/aggregate.py
python3 checks/verify.py
```

The demo has four taxa and six pair-supported markers, with no universal marker.
After one marker is replaced by an arbitrary profile, the decoder recovers
`(1,2,3,5)/11`. Equal-depth pooling yields a different composition.

The check suite passed **181,369 exact checks**, including all three-taxon support
families, the cut-distance bound and its witnesses, exhaustive small
error/erasure ambiguity, max flow against direct cut enumeration, and calibrated
decoding under marker corruptions and erasures. Erased reports can be absent.
The prototype retains all certificates; this adds `O(nm)` space beyond the
`O(p+n+m)` working storage of a streamed implementation.

## Formalization and verification status

**Source-reviewed, uncompiled Lean draft.** No Lean compilation, kernel check,
enforcing axiom-audit execution, or Palomar Comparator run is claimed. The
proof library and Solution have no source-level proof holes or custom axiom
declarations. Deliberate `sorry` placeholders occur only in the independent
Challenge. Source inspection used Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the pinned manifest.

| Paper | Lean declarations |
|---|---|
| Lemma 1 | `calibrated_ratio` |
| Lemma 2 | `sameGlobal_iff_normalized_eq`, `sameRatios_iff_profile_eq` |
| Theorem 3 | `cut_subset_disagreements`, `twoLevel_distance`, `twoLevel_not_same`, `distanceBound_iff_cutBound` |
| Lemma 4 | `confusable_iff_distance_le` |
| Theorem 5 | `robust_iff_cut` |
| Lemma 6 | `path_product_exact`, `contaminated_paths_le` |
| Theorem 7 | `decoder_correct` |
| Corollary 8 | `normalize_ratios` |

The formal distance theorem uses the equivalent lower-bound characterization
for every `k`, together with exact two-level attainment. Positive weights and
their normalized compositions are connected by a proved bridge. Empty and
singleton marker supports and repeated supports are handled directly.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`: the pinned
Lean project is in `lean/`, paper in `docs/`, and independent Palomar files in
`lean/palomar/MarkerAggregation/`. The **12 Challenge/Solution signatures match
literally**. The Challenge copies definitions and imports only Mathlib.

Source checks (executed):

```sh
python3 lean/scripts/check_package.py
```

Remaining machine-verification steps:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MarkerAggregation/comparator.json
```

The project path for submission is
`tipp.3-robust-marker-aggregation/lean`; the metadata is
[`formalization.yaml`](lean/palomar/MarkerAggregation/formalization.yaml).
The enforcing audit script is adapted from the reference package. Its execution
is still pending. Do not submit the source-review claim as a kernel-verification
claim.

## Prior work and novelty scope

[TIPP (2014)](https://doi.org/10.1093/bioinformatics/btu721) states the aggregation
direction. [TIPP3 (2025)](https://doi.org/10.1371/journal.pcbi.1012593) retains
pooling in its pipeline description. The measurement model is consistent with
the multiplicative efficiency framework of
[McLaren, Willis and Callahan (2019)](https://doi.org/10.7554/eLife.46923).

The ingredients have substantial prior theory: finite-code error/erasure
correction; [Ford–Fulkerson flow](https://doi.org/10.4153/CJM-1956-045-5);
[Dolev's fault-tolerant connectivity framework](https://doi.org/10.1016/0196-6774(82)90004-9);
[Lerman–Shi robust synchronization](https://doi.org/10.1007/s10208-021-09532-w);
and [Duncan–Kileel higher-order synchronization](https://doi.org/10.1007/s40687-026-00627-w).
They are credited, not claimed as new. The intended contribution is the precise
conditional-marker model, exact marker-level threshold, and certified
aggregation application. The search did not locate an identical TIPP-facing
characterization, but publication novelty requires further expert review.

## What remains open

- A useful finite-read estimator and nonasymptotic error bounds when good marker
  profiles are noisy. Exact majority can fail on such data.
- Efficiency calibration, sampling zeros, unknown supports, and taxonomic
  coarsening within genes.
- Benchmarks against TIPP pooling and other marker combiners.
- Lean elaboration/kernel validation and the independent Comparator check.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI ChatGPT (GPT-6 Astra Pro, multi-agent
session) wrote the proof draft, implementation, manuscript, and packaging.
Agent source review is not human peer review. Apache-2.0, as in the parent repo.
