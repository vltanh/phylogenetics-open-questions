# When can gene adjacencies be Markov characters?

**Status: Partial** for the original catalogue question. The DCJ marginal-generator characterization is claimed; a complete statistical theory of MLBE, MLBE2 and MLME remains open.

**Question:** `hu2011.1` — mathematical and statistical analysis of gene-order
encodings for maximum-likelihood phylogenetics.

This package gives a complete characterization for the full perfect-matching
DCJ model. With **at least three genes**, every possible adjacency has an exact
two-state Markov marginal, valid for every initial genome, **if and only if all
allowed DCJ events have one common rate**. Rates may initially depend on the
entire current genome; they need not be reversible or positive. In fact, the
creation-rate condition alone forces uniformity.

There are two useful strengthenings:

- If every adjacency-creation rate varies by at most `ε` between absent genomes,
  every pair of allowed event rates differs by at most `3ε`. The checker includes
  a constructive mismatch certificate using four event-rate evaluations. The
  constant `3` is optimal, attained by strictly positive rates on three genes.
- For **two genes**, the exact exceptional family is `q(i,j) = r(j)` for the three
  possible matchings and distinct states `i,j`. The positive choice `r = (1,2,3)`
  is nonuniform, proving the size threshold is sharp.

The model allows every perfect matching on a fixed set of distinct extremities.
It does not include duplication, gene loss, a fixed chromosome count, or special
root laws. It analyzes exact marginal models; **the original broad request about
MLBE/MLBE2/MLME is only partially addressed**. No consistency result for those
estimators, independence of adjacency characters, or full-genome likelihood
algorithm is claimed.

## Paper and proofs

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/AdjacencyRigidity/Defs.lean),
  [concrete matching bridge](lean/AdjacencyRigidity/Matching.lean),
  [main proofs](lean/AdjacencyRigidity/Main.lean), and
  [two-gene boundary](lean/AdjacencyRigidity/Small.lean), and
  [optimal constant](lean/AdjacencyRigidity/Sharp.lean).
- [Independent Challenge](lean/palomar/AdjacencyRigidity/Challenge.lean),
  [Solution](lean/palomar/AdjacencyRigidity/Solution.lean),
  [Comparator configuration](lean/palomar/AdjacencyRigidity/comparator.json), and
  [v0.4 metadata](lean/palomar/AdjacencyRigidity/formalization.yaml).
- [Source audit and scope](docs/SOURCE_AUDIT.md),
  [batch selection](docs/SELECTION.md), and
  [verification record](docs/VERIFICATION.md).

**Verification status:** the mathematical arguments and Lean source have been
reviewed by agents. Every proof-development declaration and Solution target has
a complete body, without proof admissions or new axioms. The Challenge has
14 intentional placeholders. **Lean compilation, kernel axiom auditing,
Comparator, and NanoDa were not run**; elaboration errors may remain. These are
reviewed proof drafts, not kernel-verified results.

## Exact checks

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The independent generator enumerates actual two-edge reconnections rather than
reusing the Lean conjugation definition. It verifies **1,068 genomes, 20,256
directed events, 40,512 creation cases, 5,196 destruction cases, and 900
constructive bias certificates**. Equality constraints on all creation rates
have dimension three on two genes and dimension one on three, four, and five
genes. These finite checks supplement the arbitrary-size proof.

| Genes | Genomes | Directed DCJs | Dimension of compatible rate space |
| ---: | ---: | ---: | ---: |
| 2 | 3 | 6 | 3 |
| 3 | 15 | 90 | 1 |
| 4 | 105 | 1,260 | 1 |
| 5 | 945 | 18,900 | 1 |

The checker also verifies all 90 directed events of a strictly positive three-gene
rate function with gain oscillation `1` and event-rate spread `3`. This proves the
universal factor `3` is optimal; the Lean draft exhausts all fifteen concrete
matchings and all valid creation comparisons using kernel-reducible finite decisions.
The finite decisions have not been executed by Lean.

## Reproduction and submission

Lean and Mathlib are pinned to `v4.37.0-rc1`; the lockfile follows the reference
package. To perform the checks that have not yet been run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AdjacencyRigidity/comparator.json
```

Rebuild the paper with `pdflatex paper.tex` twice in `docs/`.
The Palomar project path is `hu2011.1-encoding-analysis/lean` in the repository.
The [source archive](submission/palomar-submission.tar.gz) is prepared for submission;
rebuild it with `python3 checks/package_submission.py`. **No Palomar submission or
acceptance is claimed**. See [submission notes](docs/SUBMISSION.md).

## Prior work and credit

Hu et al. (2011) posed the mathematical-analysis question. Lin et al. (2013),
Hu et al. (2014), and Zhou et al. (2017) developed the encoding methods further.
**Biller, Guéguen, and Tannier (2015) already derived the exact uniform-DCJ
single-adjacency recurrence and breakpoint mean.** Those formulas are credited,
not presented as new. The proposed contribution is the converse classification
for arbitrary state-dependent generators, its sharp quantitative form, and the exact
small-state exception. Literature searches did not locate this characterization;
exhaustive novelty certification and human peer review remain pending.

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the proof, wrote
the manuscript, Lean draft, and executable checks, and reviewed the result.
Licensed under the repository's Apache-2.0 license.
