# A guard obstruction to metricizing the Wang–Jiang star reduction

**Claimed complete answer to the fixed-construction question.** Changing the symmetric score table alone cannot make Wang and Jiang’s bounded-degree Max Cut construction an L-reduction for metric star alignment. With any genuine fixed metric, its padding strings force quadratic target cost on a matching whose maximum cut has linear size. The proof also covers nonnegative symmetric triangular tables with zero-cost distinct symbols or positive letter self-scores. For the exceptional tables, a polynomially constructible string distinct from every leaf attains the star optimum. An L-decoder for that case would solve bounded-degree Max Cut exactly. [Wang and Jiang, Table 4 and Theorem 7](https://doi.org/10.1089/cmb.1994.1.337) · [Paper](docs/paper.pdf)

**Broader metric approximation hardness remains unresolved here.** Proving MAX SNP-hardness with a different graph-to-string construction remains open in the sources we found. Binary Levenshtein median string and star alignment under arbitrary symbol metrics already have published exact NP-hardness results. The literature also contains approximation schemes relative to banded or bounded-gap optima. [Nicolas and Rivals](https://doi.org/10.1016/j.jda.2004.08.015) · [Elias](https://doi.org/10.1089/cmb.2006.13.1323) · [Ma, Wang and Li](https://doi.org/10.1016/j.jcss.2007.03.012)

The original construction includes all padding lengths from zero through 5n(k+1) on one common suffix. Their number exceeds that of all other leaves combined. If padding costs anything, well-separated pairs of these strings force the target optimum above any fixed multiple of the source optimum. A positive self-score on either common suffix symbol gives a second quadratic lower bound. With both costs zero, a longer, fresh padded suffix realizes the optimum for any choice of the other strings. [Manuscript source](docs/paper.tex) · [Formal dichotomy](lean/StarGuard/Main.lean)

## Prior work and scope

The check covered the question file, repository drafts and historical PRs, the original reduction, and searches for metric star and median-string approximability, table-only modifications, wildcard padding and bounded-degree hardness. Wang, Jiang and Lawler explicitly restrict their approximation scheme to degree-bounded trees. Nicolas and Rivals and Elias establish metric NP-hardness for exact computation. Manthey’s metric approximation hardness concerns weighted sum-of-pairs objectives. These results do not establish unrestricted metric approximation hardness on a prescribed star. We found no prior analysis of the majority of padded labels in this particular reduction. [Wang, Jiang and Lawler](https://www.cs.cityu.edu.hk/~lwang/research/alg96.pdf) · [Manthey](https://ris.utwente.nl/ws/files/275801305/Manthey2003non_approximability.pdf)

The [Lean definitions](lean/StarGuard/Defs.lean) implement the pairwise minimum by the three optimal-alignment transitions. They reproduce the exact guard strings. All other leaves are quantified universally subject to the published upper bound on their number. The disjunction holds even if an adversary changes every one of those other leaves. The assumption P ≠ NP enters only in the usual consequence of applying a polynomial-time L-decoder to the fresh optimal witness under the usual fixed rational (or polynomial-time comparable) score encoding. The source asks about changing the score scheme in the existing proof, which this fixed-construction obstruction answers negatively. A different graph-to-string construction concerns a broader hardness question.

## Verification and Palomar

The four paper theorems map to sixteen [Challenge statements](lean/palomar/StarGuard/Challenge.lean). The [registry metadata](lean/palomar/StarGuard/formalization.yaml) lists the mapping. Lean, NanoDa and con-ron accepted all sixteen in sandboxed Comparator. The December 1, 2026 replay preserves all original Lean files, 29 theorem/lemma declarations, 16 targets and configuration byte-for-byte; the enforcing axiom audit covered all 141 declarations in the library and Solution, permitting only `propext`, `Classical.choice`, and `Quot.sound`. The [independent finite checks](checks/verify.py) passed on 20,400 pairs of guard-bound assertions, 11,560 fresh-center comparisons, 4,116 padding-chain distances and 160 source cardinality checks.

```sh
python3 checks/verify.py
tectonic docs/paper.tex
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarGuard/comparator.json
```

The [source-scope and verification report](docs/VERIFICATION.md) records the original-question boundary, primary sources and executed evidence. [Submission instructions](SUBMISSION.md), the deterministic [standalone archive](submission.zip), and its [checksum](submission.zip.sha256) support reproduction. The standalone source tree has its Apache license at the root. Use `lean` for the project, `lean/palomar/StarGuard/comparator.json` for Comparator and `lean/palomar/StarGuard/formalization.yaml` for registry metadata. [License](LICENSE) · [Provenance](docs/CREDITS.md)
