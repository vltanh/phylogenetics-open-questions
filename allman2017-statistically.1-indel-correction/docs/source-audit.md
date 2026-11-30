# Source audit and research checkpoint

Updated on 2026-11-29 for `allman2017-statistically.1`.

## Question and priority

Allman, Rhodes and Sullivant ask for theoretically justified alignment-free
corrections under an explicit indel model. The original article is
*Statistically Consistent k-mer Methods for Phylogenetic Tree Reconstruction*,
Journal of Computational Biology 24 (2017), 153–171:
https://doi.org/10.1089/cmb.2015.0216.
The authors' manuscript is https://eallman.github.io/papers/kmer_paper.pdf.

At initial selection, a fresh repository clone and exact question-family PR
search found no matching draft. This work has one question directory and one
PR; this continuation strengthens that existing draft. It does not open another
PR for a neighboring formulation of the same question.

## Primary work that limits the novelty claim

- Daskalakis–Roch (2013), *Alignment-free phylogenetic reconstruction: Sample
  complexity via a branching process analysis*, Annals of Applied Probability
  23, 693–721, https://doi.org/10.1214/12-AAP852, already derive centered-sign
  regressions, fork covariances and an alignment-free reconstruction method.
  A first-order centered metric alone was rejected as a new contribution.
- Xue–Legried–Fan, arXiv:2410.09620v2 (2024),
  https://arxiv.org/abs/2410.09620, already prove joint identifiability of root
  sequence, phylogeny and mutation rates under binary TKF91. Theorems 2–3 use
  length and one-mer moments, and their tree result uses length covariance.
  The present work cannot claim the first moment-based indel inverse or the
  first length-based tree identification theorem.
- Their fixed unknown ancestor and common-rate continuous-time setting differ
  from our hidden iid uniform ancestor and branch-specific finite channels.
  The new formulas use the fourth-degree `Q_i Q_j` moment to recover each
  internal mean, then third-degree `L_i S_i S_j` to label individual survival
  and insertion parameters. A fixed-root substitution inverse cannot simply
  be averaged over unknown uniform root letters without losing information.
- Hera–Medvedev–Koslicki–Blanca, WABI 2025,
  https://doi.org/10.4230/LIPIcs.WABI.2025.16, and Algorithms for Molecular
  Biology 21 (2026), 15, https://doi.org/10.1186/s13015-026-00299-9,
  already estimate rates under geometric insertion with known input sequences.
  Their theoretical observables include ancestral spans with specified
  mutation histories; their 2026 inverse uses nonuniform ancestral composition.
  Our literal leaf-count observations and finite channel are different.
- Fan–Legried–Roch (2022), https://doi.org/10.1214/22-AAP1805, preclude treating
  fixed-k population identifiability as a single-growing-sequence consistency
  result. The replicated-locus observation regime is part of our statement.

The proposed contribution is the combined ancestral-mean/mixed-intercept inverse
and its branch-specific pure-substitution correction on arbitrary trees. The
supporting shared-deletion two-mer formula and complete two-leaf label ambiguity
are also retained. Targeted primary-source searches found no exact duplicate;
this is not exhaustive novelty certification or human peer review.

## Routes pursued and stopped

1. Full count tensors were replaced by scalar sign contrasts to make cancellation
   explicit. The first package proved an observed-ancestor inverse.
2. The next extension derived two-leaf overlapping-window laws, including all
   shared deletion gaps, and characterized every selected-moment indel labeling.
   A known-length three-leaf star then resolved that ambiguity.
3. A generalized first-order sign metric was checked against Daskalakis–Roch and
   rejected as insufficiently new. A local finite-range nonclosure argument
   was also deprioritized once the stronger inverse became available.
4. The current result uses `Q=(S²−L)/2`, not a contiguous two-mer, to recover the
   expected length at every LCA. The mixed statistic `T=L*S` yields a path
   intercept whose difference isolates every survival probability. This closes
   the previous unknown-root-length and general-tree population gaps for the
   stated channel. Internal normalized length variance supplies the hierarchy;
   the corrected sign covariance supplies the pure substitution distance.
5. Independent review extended the new inverse to insertion probability one.
   Exact checks cover both a positive-variance internal edge with `u=1` and
   deterministic pendant doubling. The older adjacency inverse retains its
   separate `u<1` restriction.

## Established scope

For any finite rooted tree with at least three leaves and no unary internal
vertices, positive survival and substitution correlation, and positive offspring
variance on internal edges, the mathematical inverse determines the rooted
hierarchy, unknown fixed positive integer root length, all insertion/survival
parameters, and the pure substitution path metric. Multifurcations and zero
substitution lengths are allowed. The two root-edge correlations at a binary
root are determined only through their product by the selected moments; no
claim about equality of complete leaf-sequence laws is made.

The formal probability bridge constructs literal emitted strings and the entire
joint leaf law. All selected-fork moment identities and their inverse formulas
are derived. Hierarchy reconstruction is proved for an arbitrary finite laminar family,
and a final theorem composes it with moments of one common generated tree.
The structural certificate gives route/context/path relations; strict heights
and moment identities are derived. Automatic certificate construction and
global edge-witness selection remain explicitly unformalized.

## Remaining work

- Extend the result to zero-variance internal edges, other insertion-count laws,
  nonuniform letter composition, and useful non-Bernoulli indel models.
- Establish and implement finite-sample estimation from replicated loci,
  including topology separation, stability, and uncertainty.
- Complete automatic construction of the structural placement certificate
  between generative tree and clade hierarchy, global all-edge witness selection,
  and executable refinement. The certificate-based stochastic-to-topology
  composition itself is now proved.
- Run Lean elaboration, kernel dependency audits, Comparator and NanoDa, followed
  by external source/priority review. These were not run in this task.

## Other catalogue screening in this continuation

The exact censored-binomial inverse considered for Leimeister 2017 reduces to
known-background finite exponential recovery, and does not justify the original
greedy one-to-one match selection. A reverse-complement interval construction
for Thankachan 2017 would be an implementation of already known orientation
handling. Neither yielded a sufficiently distinct theorem, so no new directory
or PR was created for those routes. Work continued on the stronger Allman inverse
and the credited exact-counting integration in the separate Bromberg question.
