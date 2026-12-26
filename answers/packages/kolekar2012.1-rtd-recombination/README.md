# Return-time profiles and invisible single crossovers

Partial result for [kolekar2012.1](../../../questions/kolekar2012.1.json).

The fixed-separator characterization includes the empty list and needs K at least two. The aligned crossover works for every positive K with both raw parents available and only the query compressed. Lean proves the prefix and suffix moment recurrences for occurrence lists. Statistical calibration and algorithm cost are outside the proof.

## Results

- **Exact characterization.** For strings `C^L A^a1 C^L ... A^ar C^L` whose runs all have length at least `K ≥ 2`, complete word-specific return multisets through length `K` agree exactly when the full A-run multiset and both boundary-deleted run multisets agree. For nonempty lists, this is equivalent to the same full multiset and first/last run lengths. The separator length `L` is fixed.
- **Unbounded word lengths.** For every `K ≥ 1`, there are two literal DNA parents and a novel, aligned single-crossover mosaic of length `13K+2`, cut at `7K+1`, with identical complete RTD profiles for every word of length at most `K`. The proof uses the author's greedy non-overlapping match convention, including its discarded prefix/suffix and inter-match gap definition.
- **Known parents do not repair the lost query information.** Even a classifier given both full raw parents cannot always distinguish a pure parental query from this novel mosaic when the query is supplied only as a global RTD profile. Every randomized classifier has worst error at least one-half on the two cases. Full query sequence access would distinguish them.
- **Practical component.** The supplied scanner computes fragment RTD moments at every candidate breakpoint with at most two changed word contributions per step. Precomputed greedy suffix summaries handle the changing matching phase correctly. The scanner is exploratory, with no significance or consistency claim.

The complete histogram obstruction is stronger than equality of the mean/standard-deviation vectors used by the original method. This is a worst-case result, not an empirical failure claim about ordinary bacterial datasets.

## Paper and proof

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Canonical literal definitions](lean/RTDMosaic/Defs.lean).
- `Windows.lean` and `Occurrences.lean` cover actual substring and occurrence classification.
- `Greedy.lean` and `Histograms.lean` cover greedy arithmetic progressions and all return formulas.
- `Fibre.lean` and `Witness.lean` cover exact characterization and arbitrary-`K` crossover construction.
- [Paper-to-Lean map](docs/PAPER_LEAN_MAP.md).
- [Independent Challenge](lean/palomar/RTDMosaic/Challenge.lean), [Solution](lean/palomar/RTDMosaic/Solution.lean), and [submission instructions](SUBMISSION.md).

See the [matching convention](docs/SOURCE_AUDIT.md) and [proof outline](docs/REVIEW.md).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package.py --check
python3 src/rtd_mosaic.py examples/mosaic_k5.fasta --k 3 --minimum-fragment 20
```

The default scanner uses exact rational squared discrepancies of **mean and variance**. Add `--metric mean-sd` for squared Euclidean mean/standard-deviation discrepancy in floating arithmetic. Taking its square root gives the published distance and preserves its ranking. Rankings can differ between the mean/variance and mean/SD choices. Neither score is a recombination probability or p-value. The fixed-`k` implementation has `O(n)` occurrence/moment updates and `O(nk)` character work from explicit word slicing. Exact rational bit costs are additional.

The mathematical checks and scanner use Python's standard library. Packaging additionally uses PyYAML and jsonschema. Install the ranges in `checks/requirements.txt` if needed. The official v0.4 schema is included for a reproducible metadata check.

The [finite checks](checks/verification.json) compare the run formulas and breakpoint scan with direct regular expression matching. The [source checks](checks/package-verification.json) verify the interface, schema and archive.

## Lean verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/RTDMosaic/comparator.json
```

The project pins Lean/Mathlib at `v4.37.0-rc1`.

## Credits and license

Licensed under Apache-2.0. See [LICENSE](LICENSE).
