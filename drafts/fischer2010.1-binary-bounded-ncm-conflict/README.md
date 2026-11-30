# Strict binary MP/ML conflict under bounded no common mechanism

This research draft answers question **`fischer2010.1`**: binary maximum parsimony (MP) and bounded no-common-mechanism maximum likelihood (ML) can have **disjoint global optimum sets**. The construction works for every cap

\[
0<u<1-1/\sqrt2.
\]

**Verification status.** The pinned Lean build and declaration axiom audit passed. Comparator replay verified all 16 targets in Lean and Nanoda using exported environments from the shared dependency cache. The standalone Challenge has 16 intentional placeholders. The manuscript and PDF record the initial source audit.

## Result

On five taxa `a,b,c,d,e`, let `xy` denote the binary character with ones exactly on `x,y`. Use the alignment

| Character | Multiplicity |
| --- | ---: |
| `ab = 11000` | `B + 1` |
| `ad = 10010` | `B` |
| `bd = 01010` | `B` |
| `cd = 00110` | `1` |

The unique MP topology is `((a,b),(c,d),e)`, with score `5B + 2`. The competitor `((a,b),(c,e),d)` has score `5B + 3`. Its feasible likelihood divided by the **exact globally optimized likelihood of the MP topology** is at least

\[
u\,[2(1-u)^2]^{2B+1}.
\]

For every cap in the stated interval, a sufficiently large `B` makes this exceed one. Thus the unique MP topology is not an ML topology; every global ML topology is non-MP. The comparison includes all **26** unrooted five-taxon phylogenetic topologies: 15 binary trees, ten one-split trees, and the star.

Two small exact witnesses are included:

| Cap | Sites | MP score | Competitor score | Exact certified ratio lower bound |
| --- | ---: | ---: | ---: | --- |
| `u = 1/8`, `B = 2` | **8** | 12 | 13 | `282475249 / 268435456 > 1` |
| `u = 1/4`, `B = 6` | 20 | 32 | 33 | `2541865828329 / 2199023255552 > 1` |

The family gives strict conflict throughout the low-cap interval. The companion construction omits the additional `ab` column and gives a seven-site witness at `u=1/8`. [Seven-site construction](../fischer2010.1-binary-ncm-conflict/).

## Paper and exact formal correspondence

- [Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex).
- [Definitions and actual Markov model](lean/BinaryNCM/Defs.lean).
- [Continuous-box optimization](lean/BinaryNCM/Box.lean).
- [Exact polynomial certificates](lean/BinaryNCM/Certificates.lean).
- [Global parsimony comparison](lean/BinaryNCM/Parsimony.lean).
- [Single-site bounds](lean/BinaryNCM/Bounds.lean).
- [Family theorem and rational witnesses](lean/BinaryNCM/Main.lean).
- [Independent Challenge](lean/palomar/BinaryNCM/Challenge.lean) · [Solution](lean/palomar/BinaryNCM/Solution.lean).

| Paper | Main Lean declaration |
| --- | --- |
| Theorem 1(a) | `unique_mp`, `base_score`, `alternative_score` |
| Theorem 1(b,c) | `base_likelihood`, `alternative_likelihood_lower` |
| Theorem 1(d,e) | `competitor_beats_mp`, `strict_global_conflict`, `exists_nonparsimony_ml` |
| Corollary 2 | `amplifier_exists`, `conflict_for_every_low_cap` |
| Corollary 3 | `eight_site_conflict`, `twenty_site_conflict` |
| Lemma 4 | `continuous_maximum`, `independent_sites_maximum` |
| Lemma 5 | `cherry_maximum`, `cross_maximum`, the `base_*` and `alternative_*_lower` lemmas |

The code defines the actual seven-edge, eight-hidden-state Markov sum. Coordinate affinity proves that the maximum over the continuous box occurs at a corner. The upper bounds use **256 exact polynomial identities with nonnegative Bernstein coefficients**. Lean checks the identities by exact rational coefficient-list arithmetic and proves that evaluating those lists recovers the real Markov expressions. The Challenge copies the definitions verbatim, imports only Mathlib, and contains the deliberate statement holes. The library and Solution contain no proof holes.

The formal topology type is the complete explicit 26-element encoding. The paper explains why this enumerates every unrooted five-taxon phylogenetic topology; an isomorphism theorem for arbitrary graph encodings is outside the Lean model. The rational checker additionally finds a unique global ML topology for both numerical witnesses. That additional uniqueness is recorded as a computational result, not a paper theorem or Lean target.

## Reproduction and checks

The checks below use only Python's standard library and do not invoke Lean:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 lean/scripts/check_source.py
```

They recompute the graph likelihoods and polynomial certificates, compare the shared definitions, and compare all **16** source/Challenge/Solution target statements. [verification.json](checks/verification.json) records the independent exact checks.

To reproduce Lean verification from `lean/` with Lake-managed dependencies, run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BinaryNCM/comparator.json
```

Lean and Mathlib are pinned to the reference package's `v4.37.0-rc1`, including the exact dependency manifest. The audit found only the standard permitted axioms. The Comparator configuration enables Nanoda.

## Prior work and submission

[Fischer and Thatte (2010)](https://doi.org/10.1007/s11538-009-9446-2), Section 3.1, explicitly leaves strict binary MP/ML conflict open after an example with overlapping optimum sets. Their endpoint method is re-proved here, and their fixed-alignment small-cap result is consistent with this construction because its length depends on the cap. [Tuffley and Steel (1997)](https://doi.org/10.1007/BF02459467) supplies the full-cap NCM equivalence background. See [SOURCES.md](SOURCES.md) for the source audit.

The [Palomar metadata](lean/palomar/BinaryNCM/formalization.yaml), [comparator configuration](lean/palomar/BinaryNCM/comparator.json), Challenge, Solution, and strict audit are prepared. [SUBMISSION.md](SUBMISSION.md) gives the project path and verification status.

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the construction, draft proof, formal source, and checks. Apache-2.0; see the repository license.
