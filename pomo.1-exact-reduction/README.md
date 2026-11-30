# Exact sampling ranks and a state-dimension obstruction for PoMo

**Status: Partial.** The exact same-split dimension-reduction subproblem has a minimality obstruction; the broader speedup question remains open here. See [STATUS.md](STATUS.md).

This directory addresses the dimension-reduction part of **`pomo.1`** (2015):
can the rate matrix of a polymorphism-aware phylogenetic model be made smaller
while preserving all sequence likelihoods? The [paper](docs/paper.pdf) proves an
exact obstruction, together with the sampling-rank formula that makes it work.

For an alphabet of size `q ≥ 2`, virtual population size `N ≥ 2`, and `k ≥ 1`
independent draws **with replacement**, the conditional sampling matrix has rank

`q + choose(q,2) min(N−1,k−1)`.

Consequently the entire `d = q + choose(q,2)(N−1)`-dimensional PoMo state is
visible at `k = N`. A selected split flattening on `2N` sampled tips has rank
`d`, and every exact factorization through one separator on that same split
needs at least `d` linear coordinates. This includes arbitrary real factors; it is
stronger than excluding deterministic state lumping. An explicit determinant
shows that the obstruction survives small positive resolutions into binary
trees.

**Verification status:** the mathematical argument and Lean source have been
reviewed by agents, and independent exact computations pass. The Lean proof
draft has **not been compiled or checked by Lean's kernel**. Comparator,
NanoDa, and the runtime axiom audit are also pending. The proof library and
Solution have no source-level admissions or added axioms. Challenge holes are
intentional. The package is prepared for submission; no Palomar submission or
acceptance is claimed.

## Scope of the answer

The lower bound concerns a representation that preserves the displayed
species-tree split, or more generally uses a single separator across that
bipartition. A different tree topology with several crossing hidden edges is
outside this comparison. The threshold `k = N` is sharp for independent
sampling from one population, equivalently a zero-length star; it is not an
optimal tip-count assertion for arbitrary positive-branch trees. The `2N`
tips give a sufficient witness.

The comparator models are finite-state or signed real linear
representations. Nonlinear encodings by continuous latent variables are
outside the factorization argument.

For DNA, no universally exact replacement of PoMo with virtual population
`N` on the same split can use fewer than `4 + 6(N−1)` hidden states. A
smaller virtual population cannot preserve every sequence likelihood by
retuning rates. The result leaves open useful approximations, restrictions
to particular data or summaries, and exact speedups that retain the state
dimension. It does not settle every computational aspect of `pomo.1`.

## Why the sampling result is needed

PoMo's hidden states consist of the `q` pure populations and the `N−1`
interior frequency points on each of the `choose(q,2)` allele pairs. The
observed alphabet can contain only a single allele at each tip. Full-state
identifiability therefore does not by itself supply the needed observation
rank calculation.

The proof keeps one canonical word for every nonzero column type: the pure
words `a^k` and the mixed words `a^j b^(k−j)` for `a < b`. Every other column
is either zero, because it uses three or more alleles, or is a duplicate.
The canonical matrix consists of an identity block and one rectangular
Bernstein block for each allele pair. Scaled projective Vandermonde
determinants give the exact rank, including all deficient cases `k < N`.

At `k = N`, write the nonsingular canonical matrix as `M`. For positive
root weights `w` and an invertible connecting transition `P`, the selected
flattening is

`F = Mᵀ diag(w) P M`.

Its determinant is `det(M)^2 · (∏ w) · det(P)`, so its rank is `d`.
Any factorization `F = A B` through `h` coordinates has rank at most `h`.
The positive binary-tree application uses the standard finite-state
pruning formula and invertibility/continuity of the matrix exponential as
background. Rooting inside the central edge gives an invertible endpoint
joint matrix `P_Lᵀ diag(w) P_R`; normalizing its rows gives the transition
`P` above. This supplies a rooted binary witness without assuming
reversibility. The new formal development covers the literal sampled-word
matrix and the finite-matrix obstruction; it does not include a formal
graph or continuous-time Markov-chain library.

## Paper and proof correspondence

The paper's parameters correspond to Lean's `r = N−1` and `s = k−1`.
`State q r` is the tagged set of population states; `frequency` maps a
state to its probability vector. `wordProbability` is the actual product
law along an ordered word, and `fullSamplingMatrix` includes all `q^k`
words. The canonical block matrix is proved equal to those word
probabilities, and its column span is proved equal to the full matrix's
column span.

| Paper result | Main Lean declarations |
| --- | --- |
| Lemma 2.1: distinct states and probability vectors | `card_states`, `frequency_injective`, `frequency_nonnegative`, `frequency_sum` |
| Lemma 2.2: exact word-column compression | `canonical_word_length`, `sampling_entry_is_probability`, `full_word_column`, `canonical_column_in_full` |
| Lemma 2.3: explicit positive minor | `selected_matrix_det`, `selected_matrix_det_pos` |
| Theorem 2.4: exact sampling rank | `sampling_rank`, `full_sampling_rank` |
| Corollary 2.5: sharp sampling threshold | `full_sampling_rank_iff` |
| Theorem 3.1: minimum separator dimension | `split_witness_determinant`, `split_witness_rank`, `no_smaller_factorization` |
| Theorem 3.2: continuous persistence | `witness_persists` |

All names in this table belong to namespace `PomoReduction`. The
[Challenge](lean/palomar/PomoReduction/Challenge.lean) imports only Mathlib
and independently states 16 targets using a verbatim copy of the definitions.
The [Solution](lean/palomar/PomoReduction/Solution.lean) repeats the target
signatures exactly and uses the proof library.

## Verification and reproduction

Checks that have been run:

```sh
python3 lean/scripts/sync_targets.py --check
python3 checks/verify.py
python3 checks/independent_ctmc.py
```

The first command checks shared definitions, all target signatures, exact
dependency pins, and absence of `sorry`, `admit`, or custom `axiom`
declarations in the proof library. It is a source check, not a Lean check.

`checks/verify.py` uses only Python's standard library and exact rational
arithmetic. It independently constructs probabilities from frequency
vectors, then uses Gaussian elimination:

| Check | Cases |
| --- | ---: |
| Canonical rectangular ranks, `q = 2…5`, `N = 2…7`, `k = 1…9` | 216 |
| Explicit selected determinants on the same grid | 216 |
| Full ordered-word ranks, `q = 2…4`, `N = 2…5`, `k = 1…4` | 48 |
| Zero-or-canonical full-word columns | 1,960 |
| Exact split determinant identities | 12 |

The separate `checks/independent_ctmc.py` requires **NumPy, SciPy and SymPy**.
It checks 48 full-word tables exactly, including normalization and column
compression. It also evaluates literal pruning on 36 strictly positive
binary neutral-Moran trees. All selected flattenings have the predicted
rank; the smallest relative singular value is about `6.43e−7`. That
floating-point component corroborates the interpretation and is not a
proof.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`, with Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its dependency lockfile.
The following formal checks are prepared but **have not been run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PomoReduction/comparator.json
```

The last command requires the Palomar/Comparator runner and its sandbox
dependencies. Its configuration requests NanoDa checking and permits only
`propext`, `Classical.choice`, and `Quot.sound`. The actual dependency axiom
set must be measured by the pending runtime audit. A source-level absence
of added axioms is not a substitute for that audit.

Rebuild the manuscript with `latexmk -pdf paper.tex` from `docs/`. The
included PDF is generated from the included TeX and visually reviewed.

## Prior work and remaining questions

The original question is from [De Maio, Schrempf and Kosiol
(2015)](https://doi.org/10.1093/sysbio/syv048), whose binomial sampling model
is the observation model used here. Reversible PoMo in IQ-TREE was already
developed by [Schrempf et al.
(2016)](https://doi.org/10.1016/j.jtbi.2016.07.042); later mutation-model,
rate-heterogeneity and bootstrap extensions are due to [Schrempf et al.
(2019)](https://doi.org/10.1093/molbev/msz043).

[Borges and Kosiol
(2020)](https://doi.org/10.1016/j.jtbi.2019.110074) prove consistency and
identifiability using full population-frequency observations. Their
Section 3 explicitly considers `[4+6(N−1)]^L` state patterns. This draft's
contribution is the exact rank after sampling down to the allele alphabet,
and the resulting minimal separator dimension. The general flattening
rank bound is established background from [Allman and Rhodes
(2008)](https://doi.org/10.1016/j.aam.2006.10.002).

Virtual-population scaling in [Borges et al.
(2022)](https://doi.org/10.1093/gbe/evab290) preserves selected summaries
such as expected polymorphic diversity; it does not claim preservation
of every sampled likelihood. These existing results and implementations
are not claimed as new. The repository's earlier PoMo Lie-algebra work
concerns a different question. See [the selection record](docs/SELECTION.md)
for the scope of the prior-work search. Novelty remains subject to
specialist review.

Unsettled directions include approximation errors for smaller virtual
populations, structured low-rank regimes, exact algorithms that keep the
full state dimension, and the smallest positive-tree witness size.

## Layout and submission

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and generated PDF.
- `lean/PomoReduction/`: definitions, literal sampling semantics, rank
  calculation, full-word compression, and separator obstruction.
- `lean/palomar/PomoReduction/`: independent Challenge, Solution,
  Comparator configuration, and `formalization.yaml` metadata.
- `lean/scripts/`: target synchronization and prepared runtime audit.
- `checks/`: exact computation and independent CTMC checks.
- [SUBMISSION.md](SUBMISSION.md): project path, targets and pending gates.

The submission project path is `pomo.1-exact-reduction/lean`. This follows
the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout.

## Provenance and license

The-Anh Vu-Le directed the research task. OpenAI Codex generated the
argument, manuscript, proof draft and checks. The coordinating agent
reviewed the mathematics and source and supplied an independent
implementation check. No independent human review or original-author
endorsement is claimed. Automation details are recorded in
[formalization.yaml](lean/palomar/PomoReduction/formalization.yaml).

Apache-2.0; see [LICENSE](LICENSE).

## Reproducible archive

The complete handoff is in [submission.zip](submission.zip), with a
[payload manifest](SUBMISSION_FILES.sha256) and [archive checksum](submission.zip.sha256).
Run `python3 checks/package_submission.py --check` to verify it. The
[coordinating review](docs/COORDINATOR_REVIEW.md) records checks and limits.
