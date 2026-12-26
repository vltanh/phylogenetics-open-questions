# Partial: RTD fibres and invisible single crossovers

**Question:** `kolekar2012.1`, Alignment-free tree inference (2012).

**Result status: Partial.** The draft gives an exact structural obstruction and a location-preserving computational component. A statistically calibrated recombination detector for bacterial genomes remains open here.

## Results

- **Exact characterization.** For strings `C^L A^a1 C^L ... A^ar C^L` whose runs all have length at least `K ≥ 2`, complete word-specific return multisets through length `K` agree exactly when the full A-run multiset and both boundary-deleted run multisets agree. For nonempty lists, this is equivalent to the same full multiset and first/last run lengths. The separator length `L` is fixed.
- **Unbounded word lengths.** For every `K ≥ 1`, there are two literal DNA parents and a novel, aligned single-crossover mosaic of length `13K+2`, cut at `7K+1`, with identical complete RTD profiles for every word of length at most `K`. The proof uses the author's greedy non-overlapping match convention, including its discarded prefix/suffix and inter-match gap definition.
- **Known parents do not repair the lost query information.** Even a classifier given both full raw parents cannot always distinguish a pure parental query from this novel mosaic when the query is supplied only as a global RTD profile. Every randomized classifier has worst error at least one-half on the two cases. Full query sequence access would distinguish them.
- **Practical component.** The supplied scanner computes fragment RTD moments at every candidate breakpoint with at most two changed word contributions per step. Precomputed greedy suffix summaries handle the changing matching phase correctly. The scanner is exploratory, with no significance or consistency claim.

The complete histogram obstruction is stronger than equality of the mean/standard-deviation vectors used by the original method. This is a worst-case result, not an empirical failure claim about ordinary bacterial datasets.

## Paper and proof

- [Six-page paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Canonical literal definitions](lean/RTDMosaic/Defs.lean).
- `Windows.lean` and `Occurrences.lean`: actual substring and occurrence classification.
- `Greedy.lean` and `Histograms.lean`: greedy arithmetic progressions and all return formulas.
- `Fibre.lean` and `Witness.lean`: exact characterization and arbitrary-`K` crossover construction.
- [Paper-to-Lean map](docs/PAPER_LEAN_MAP.md).
- [Independent Challenge](lean/palomar/RTDMosaic/Challenge.lean), [Solution](lean/palomar/RTDMosaic/Solution.lean), and [submission instructions](SUBMISSION.md).

**Verification boundary:** mathematically/source-reviewed, **uncompiled Lean proof drafts**. No successful elaboration, kernel axiom audit, Comparator or NanoDa run is claimed. All proof bodies are present; the Solution and library contain no admissions or added axioms. The Challenge's 22 intentional placeholders are separate. Source checking cannot rule out elaboration errors.

## Prior-work audit

Kolekar et al.'s 2016 RV-Typer paper already studied typing of recombinant samples and used RDP4 to screen reference sequences. It did not prove this RTD fibre theorem or provide an RTD-only universal detector. The repository had already **screened** that empirical follow-up in commit `5505f318a5153e89bf3aa0c482ad6e4b5812e671`, under `chockalingam2020.1-indel-acs/docs/SOURCE_AUDIT.md`. No earlier RTD-fibre proof draft or package was found. This screening is disclosed rather than treated as new literature.

[SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md) records the source convention, exact prior screening, primary literature, search terms, and older questions retired before this choice. [REVIEW.md](docs/REVIEW.md) records mathematical review and what remains unchecked. Novelty still requires specialist review.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package.py --check
python3 src/rtd_mosaic.py examples/mosaic_k5.fasta --k 3 --minimum-fragment 20
```

The default scanner uses exact rational squared discrepancies of **mean and variance**. Add `--metric mean-sd` for squared Euclidean mean/standard-deviation discrepancy in floating arithmetic; taking its square root gives the published distance and preserves its ranking. Rankings can differ between the mean/variance and mean/SD choices. Neither score is a recombination probability or p-value. The fixed-`k` implementation has `O(n)` occurrence/moment updates and `O(nk)` character work from explicit word slicing; exact rational bit costs are additional.

The mathematical checks and scanner use Python's standard library. Packaging additionally uses PyYAML and jsonschema; install the ranges in `checks/requirements.txt` if needed. The official v0.4 schema is included for a reproducible metadata check.

Independent regex checks passed for 2,904 run genomes, 37,752 literal formula cases, 177,147 fibre comparisons, eight aligned single-crossover examples (`K=1..8`), and 36,868 candidate breakpoint cases with 136,054 word-summary comparisons. The [receipt](checks/verification.json) reports exact counts. Finite checks support the arguments and do not prove the arbitrary-`K` statements.

To elaborate later:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RTDMosaic/comparator.json
```

The project pins Lean/Mathlib at `v4.37.0-rc1`. The prepared archive is for review and submission; no Palomar submission or acceptance is claimed.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI GPT-6 Astra Pro agents researched the question, derived the construction, wrote the proof drafts and prototype, and reviewed the mathematics/source correspondence. No human line-by-line review is claimed. Apache-2.0; see [LICENSE](LICENSE).
