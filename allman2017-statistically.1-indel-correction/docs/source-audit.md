# Source audit and remaining work

Checked on 2026-11-29 for catalogue question `allman2017-statistically.1`.

## Selection and prior work

- The catalogue asks for rigorous corrected k-mer methods using an explicit
  insertion/deletion model. The original article is Allman–Rhodes–Sullivant,
  *Statistically Consistent k-mer Methods for Phylogenetic Tree Reconstruction*,
  J. Computational Biology 24 (2017), 153–171,
  https://doi.org/10.1089/cmb.2015.0216.
  The authors' accessible manuscript is
  https://eallman.github.io/papers/kmer_paper.pdf.
- GitHub PR search for the exact question-family ID returned no matches. No
  matching directory was present in the root's fresh clone at selection time.
- A broad claim to be the first indel-rate estimator was rejected immediately:
  Hera, Medvedev, Koslicki and Blanca already provide estimators, first at WABI
  2025, https://doi.org/10.4230/LIPIcs.WABI.2025.16, and then in Algorithms for
  Molecular Biology 21 (2026), 15,
  https://doi.org/10.1186/s13015-026-00299-9.
- The 2026 paper's theoretical statistics include latent numbers of ancestral
  spans with zero mutations and exactly one deletion. Its implementation
  estimates them using k-mer matches. Its current analytic inversion also uses
  ancestral composition through a denominator involving `L − 4 c_A` and is
  singular at exactly balanced composition.
- The present channel has one potential insertion per original position and
  symmetric independent substitution multipliers. Its statistics are directly
  computable count contrasts; the expectation averages over an independent
  uniform random ancestor. That difference in observation/model regime is part
  of the statement and cannot be omitted when comparing with previous work.
- Walsh orthogonality is classical. Targeted searches did not locate the
  precise finite-channel correction, but this is not an exhaustive novelty
  certification or a claim of priority over every related moment method.
- Fan–Legried–Roch, https://doi.org/10.1214/22-AAP1805, rules out an inference
  from fixed-k moment identifiability to single-sequence phylogenetic consistency.
- Daskalakis–Roch already use centered block correlations for indel reconstruction:
  https://doi.org/10.1214/12-AAP852, Annals of Applied Probability 23(2) (2013),
  693–721. The first-order centered correlation is not a proposed new result;
  this draft focuses on exact overlapping two-mer cancellation and its joint inverse.

- Xue–Legried–Fan, arXiv:2410.09620v2 (2024),
  https://arxiv.org/abs/2410.09620, already establish joint TKF91 identifiability.
  Theorems 2–3 use length and one-mer moments. This precludes a general novelty
  claim for joint indel-rate identification. Our bounded channel, randomized
  ancestor, independent branch parameters and particular shared-gap statistic
  are distinct; no direct subsumption was found.

## Routes considered and scope decisions

1. Start from centered tensor products of the full k-mer vector. These cancel
   nonhomologous contributions but require unnecessarily large local marginal
   case analysis. Replaced by one scalar sign contrast, whose sequence-level
   cancellation is elementary Walsh orthogonality.
2. Consider geometric insertion lengths. The conditional finite-history theorem
   supports the same local mechanism, but a complete countable-probability Lean
   bridge would exceed the first package. The main theorem was narrowed to an
   exact finite Bernoulli channel instead of assuming the desired expectation.
3. The initial package stopped at an observed ancestor. The extension now proves
   the full two-leaf finite law, including arbitrary shared deletion gaps, and
   characterizes all selected-moment indel labelings. Adding observed length
   variances identifies the shared-gap factor. Three independent leaves resolve
   the two-leaf ambiguity and identify all nine branch parameters when the
   insertion-free probabilities and substitution correlations are positive.
   The ancestral sequence is hidden; its length is prescribed.
4. Avoid direct claim of long-sequence consistency. Replicated independent
   fixed-length loci are a different observation regime. The package supplies
   an estimator prototype but no concentration or efficiency theorem.

## Remaining mathematical questions

- Infer an unknown ancestral length. The exact two-leaf finite-length law and
  three-leaf parameter-identification theorem now cover a prescribed length.
- Obtain an additive tree distance, or a precise identifiability obstruction,
  for a stationary reversible indel model such as TKF91.
- Extend the full probability proof to geometric/other insertion counts and
  identify the additional measurements needed when zero probability does not
  determine insertion mean.
- Determine finite-sample performance and useful replicated-block constructions.
- Assess whether the same sign-contrast inverse or an equivalent parameterization
  already occurs in older alignment-free or population-genetic literature.

## Verification boundary

The proof is reviewed as mathematical text and Lean source. The challenge has
copied definitions and exact matching theorem signatures. No compilation,
kernel axiom audit, Comparator or NanoDa run, external peer review, Palomar
submission, or acceptance is claimed.

Independent review confirmed that the general-history conditional lemma must
retain independence of the history from all letters and mutation multipliers;
the paper states this explicitly. Two independent leaf channels share only
the ancestral letters, and all inserted signs are independent. The formal descendant is its ordered set of
active slots, with adjacency excluding every intervening active slot. A separate
Lean list/string refinement is outside this draft. The exact Python enumeration
checks this representation against ordinary counts in emitted strings.
