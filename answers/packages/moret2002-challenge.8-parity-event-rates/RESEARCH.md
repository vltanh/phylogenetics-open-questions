# Source and prior-work audit

## Original question and empirical evidence

Moret and Warnow's §8.4.3, p. 172 describes their Campanulaceae result
as evidence for both an informative gene order and a major role of
inversions. The passage is an empirical conjecture. The present draft
determines what can be identified from signed orders under one
rearrangement model. [Original chapter](https://doi.org/10.1007/3-540-36383-1_8)

Cosner, Raubeson and Jansen's 2004 Results and Conclusions give trees
inferred from chloroplast rearrangements and compare them with
sequence analyses. Knox's 2014 Results, pp. 11098–11099 and Fig. 2
trace many plastid inversions and sample additional rearrangement
types. Both studies support the role of rearrangements and report
biological structure that goes beyond a uniform, equal-content model.
They do not provide independent replicate plastomes under that model
or establish a general proportion of inversions versus transpositions.
[Cosner et al., 2004](https://doi.org/10.1186/1471-2148-4-27)
[Knox, 2014](https://doi.org/10.1073/pnas.1403363111)

## Theoretical sources and scope

- Wang and Warnow's §2.5 fixes relative event proportions across a
  tree, with Poisson total counts varying by edge. Their §4.3,
  pp. 106–107, describes the exact three types of allowed events on a
  signed circular order in a coordinate system based on marker 1.
  Theorems 2 and 9 calculate expected breakpoint distances and give
  bounds for a total-event estimator with specified mixture
  parameters. The draft uses the same uniform moves and allows
  edge-specific mixtures. It recovers the separate expectations from
  three parity summaries. [Wang and Warnow, 2006](https://doi.org/10.1137/S0097539701397229)
- Sankoff and Blanchette's §§2–3 analyze successor states and
  phylogenetic invariants under specified rearrangement constraints.
  Those observables are distinct from the anchored parity projection
  and its rate matrix. [Sankoff and Blanchette, 1999](https://static.aminer.org/pdf/PDF/000/559/069/probability_models_for_genome_rearrangement_and_linear_invariants_for_phylogenetic.pdf)
- Stevenson, Terauds and Sumner's §§2 and 4 motivate the signed
  circular representations and formally enumerate feasible cut classes.
  Simper's §§3–4 study rearrangement models on double cosets and
  associated Markov projections, also with repeated genes. The draft
  uses the unique-marker setting and computes the explicit rank,
  edge-rate recovery and sample tradeoff for its parity summaries.
  [Stevenson et al., 2023](https://doi.org/10.1007/s11538-023-01209-5)
  [Simper, 2026](https://doi.org/10.1007/s00285-026-02450-x)

## Repository audit

The catalogue and open and closed PRs were searched for
`moret2002-challenge.8`, `"Campanulaceae"`,
`"inversions" "transpositions" "parity"`,
`"inversion" "transposition"`, and `"signed" "Fourier" "genome"`.
The exact question had no prior answer. The closest drafts were #981
on a successor-state semigroup and expected quartet contrasts for pure
random inversions, #1622 on the distribution of minimum signed
reversal distance after a fixed number of inversions, and #1629 on
published rearrangement score bounds. Their observables and
conclusions do not give the three-type edgewise identification here.
[#981](https://github.com/vltanh/phylogenetics-open-questions/pull/981)
[#1622](https://github.com/vltanh/phylogenetics-open-questions/pull/1622)
[#1629](https://github.com/vltanh/phylogenetics-open-questions/pull/1629)
