# Prior-work audit and remaining question

Audit date: November 29–30, 2026. Repository base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.
Question: `fan2020-statistically.2`. Broad status: **Partial**. Scoped result:
**Claimed**, requiring independent mathematical and Lean review.

## Selection and repository avoidance

The catalogue asks whether the constructive initial-state identifiability of
Fan–Roch's Lemma 2 extends to simultaneous multiple insertions and deletions
(2020 paper, Section 5). Exact-identifier and broad all-state PR searches for
`fan2020-statistically`, `fan2020`, `indel`, and `TKF`, together with the main
tree and draft catalogue, located no earlier attempt at this question.
The coordinator also checked the adjacent older question family.

| Question/route | Decision |
| --- | --- |
| `thatte2006.4` | Excluded completely: [PR 42](https://github.com/vltanh/phylogenetics-open-questions/pull/42) explicitly addresses it through critical-TKF length moments. The present work does not extend that attempt. |
| `thatte2006.1` | Older and apparently untouched; inspected [Thatte's discussion](https://arxiv.org/pdf/q-bio/0608017). Generic rejection screening or delayed acceptance would reproduce standard sampling arguments without a substantial phylogenetic guarantee. Parked before claiming a result. |
| `fan2020.1` | Different identifier and observation experiment, already approached in [PR 209](https://github.com/vltanh/phylogenetics-open-questions/pull/209), the fixed-spectrum obstruction. Excluded. |
| Joint TKF parameter recovery | Excluded: [PR 206](https://github.com/vltanh/phylogenetics-open-questions/pull/206), including critical and richer-alphabet parameter inverses. |
| Arbitrary-height reconstruction | Excluded: [PR 207](https://github.com/vltanh/phylogenetics-open-questions/pull/207). |
| Finite-channel indel correction | Excluded adjacent route: [PR 124](https://github.com/vltanh/phylogenetics-open-questions/pull/124). |
| TKF92 reversal / Rivas normalization | Excluded adjacent attempts: PRs [254](https://github.com/vltanh/phylogenetics-open-questions/pull/254) and [256](https://github.com/vltanh/phylogenetics-open-questions/pull/256). |

The full family selection audit is [SELECTION.md](SELECTION.md). The selected
result concerns whole-string transition laws with a known generator, not
moments of a TKF91 length process or a fixed spectrum.

## Primary literature inspected

1. Fan and Roch (2020), *Statistically consistent and computationally efficient
   inference of ancestral DNA sequences in the TKF91 model under dense taxon
   sampling*, [DOI](https://doi.org/10.1007/s11538-020-00693-3),
   [full author preprint](https://arxiv.org/html/1707.05711v3).
   Lemma 2 is constructive for TKF91; Section 5 asks about block events. That
   full efficient reconstruction problem is not represented as solved here.
2. Fan and Roch (2018), *Necessary and sufficient conditions for consistent
   root reconstruction in Markov models on trees*,
   [DOI](https://doi.org/10.1214/18-EJP165),
   [full author preprint](https://arxiv.org/pdf/1707.05702).
   Appendix A already proves initial-state identification for uniformly
   bounded-rate chains and reversible chains. Its analytic continuation and
   Chapman–Kolmogorov strategy is explicitly credited. Theorem 1 supplies
   the cited big-bang-tree existence implication after our new criterion
   verifies initial-state identification. Its theorem is not re-proved here.
3. Nelson (1959), *Analytic vectors*,
   [DOI](https://doi.org/10.2307/1970331),
   [author's historical account](https://www.ias.edu/ideas/2016/nelson-vectors).
   Factorial operator-power bounds and continuation from analytic vectors
   are classical. This package's mathematical contribution is a directly
   verified event-growth criterion and block-indel application, not a new
   analytic-vector principle or a general Markov-group theorem.
4. Van Moorsel and Sanders (1994), *Adaptive uniformization*,
   [DOI](https://doi.org/10.1080/15326349408807313),
   [author-institution record](https://experts.illinois.edu/en/publications/adaptive-uniformization/).
   The finite forward approximation with increasing proposal rates is this
   established method. The rational checker is an implementation and example
   certificate, not a claim to have invented uniformization.
5. Ezawa (2016), *General continuous-time Markov model of sequence evolution
   via insertions/deletions: are alignment probabilities factorable?*,
   [DOI/full article](https://doi.org/10.1186/s12859-016-1105-7).
   General string-valued and overlapping-block indel model formulation is
   previous work. This reference was checked for matching identification
   claims; its alignment-probability problem differs from the present one.
6. Anderson (1991), *Continuous-Time Markov Chains: An Applications-Oriented
   Approach*, and [Lalley's primary course notes](https://statistics.uchicago.edu/~lalley/Courses/312/ContinuousTime.pdf).
   These supply the standard stochastic transition-function and
   nonexplosion background. They are not formalized as new results here.

Searches included the original question/title with `multiple`, `block`,
`initial-state identifiability`, `nonreversible`, `linear growth`, `analytic
vectors`, and `Markov semigroup injective`. Both web search systems were used;
source papers and author/publisher copies were preferred. No matching prior
theorem for this precise nonreversible event-growth class was located.
This is a targeted priority audit, not a claim of exhaustive literature coverage.

## Established scope and why it advances the original direction

For known generators with finite event lists, bounded positive size increments,
and linear event-rate growth, every finite signed ancestral law is identifiable
at all finite times. This includes unknown finite mixtures. The concrete example
has genuine two-letter insertions, three-letter deletions, unbounded total rates,
and a one-way generator edge, so neither earlier sufficient class simply
subsumes it. Context dependence does not break the argument when the whole
observed string remains the Markov state.

The finite-support expansion is carried through the actual generator rows:
support growth, variation product, derivative ladder, factorial estimate,
future-zero propagation, and Taylor backward continuation are proved in the
proposed Lean source. The proof does not assume the desired derivative estimate
or identify a moment map without connecting it to the stochastic law.

For computable finite event lists/rates, computable elapsed time and supplied
computable domination constants, adaptive uniformization gives certified finite
probability approximations. Finite observation separation guarantees termination
of a search for pairwise-distinguishing coordinates on a finite candidate set.
This constructive consequence has no useful uniform complexity guarantee yet.

## Remaining work

- Efficient and numerically stable reconstruction over strings of unknown
  length, with sample and time bounds comparable to the original paper.
- Unbounded insertion-length distributions; arbitrary deletion length alone
  already falls within the theorem when total rates remain linear.
- Latent-fragment models whose observed concatenation is not itself Markov.
- Joint recovery of the generator, elapsed time, or tree.
- Infinite-support ancestral mixtures and quantitative inverse conditioning.
- Lean elaboration, kernel and independent Comparator/NanoDa verification,
  followed by specialist review of novelty and the exact biological scope.
