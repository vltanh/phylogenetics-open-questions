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
- In the accessible 2024 manuscript, their fixed unknown ancestor and common-rate continuous-time setting differ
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
   stated channel. The lexicographic pair of normalized length variance and ancestral mean now supplies the quotient hierarchy; the corrected sign covariance supplies the full original substitution distance.
5. Independent review extended the new inverse to insertion probability one.
   Exact checks cover both a positive-variance internal edge with `u=1` and
   deterministic pendant doubling. The older adjacency inverse retains its
   separate `u<1` restriction.

## Established scope

**Original question: Partial. Scoped finite-channel result: Claimed.**
For any finite rooted tree with at least three leaves and no unary internal
vertices, positive survival/substitution correlations and insertion probabilities
in [0,1], the inverse determines the rooted indel quotient, unknown fixed positive
root length, retained insertion/survival parameters and original pure-substitution
metric. No positive internal-variance assumption is needed. A zero-variance edge
has p=1,u=0 or p=u=1; the latter doubles mean length and remains distinguishable.
The former is contracted only in the indel reconstruction. A separate normalized
sign metric recovers the unrooted tree up to degree-two root suppression and
full-identity internal edges, including hidden pure-substitution branches.

Actual literal-string tree laws imply every inverse identity. The final quotient
hierarchy theorem composes these observed moments with a generic ordered-height
reconstruction under explicit structural path/route certificates. Automatic
certificate construction, global witness selection, classical additive-tree
uniqueness and Python refinement are explicitly outside the Lean source.

### Additional primary-source audit

- Xue–Legried–Fan's final article appeared November 17, 2026, as *Joint
  Identifiability of Ancestral Sequence, Phylogeny, and Mutation Rates Under an
  Indel Model*, https://doi.org/10.1177/15578666261504447,
  https://pubmed.ncbi.nlm.nih.gov/43042546/. The final abstract describes a model
  similar to TKF91. The full text was unavailable; detailed model comparisons
  above concern accessible arXiv:2410.09620v2, not a certified unchanged final
  version. This limits the priority audit and is disclosed in the manuscript.
- Ganesh–Zhang, *Optimal Sequence Length Requirements for Phylogenetic Tree
  Reconstruction with Indels*, STOC 2019, https://arxiv.org/abs/1811.01121v3,
  already allow asymmetric and edge-specific indel probabilities under other
  diameter/branch-length conditions. Heterogeneous-indel topology reconstruction
  is not a novelty claim here.
- Buneman (1971), *The Recovery of Trees from Measures of Dissimilarity*,
  Mathematics in the Archaeological and Historical Sciences, pp387–395,
  supplies the classical additive-tree reconstruction ingredient. Bibliographic
  record: https://www.research.ed.ac.uk/en/publications/the-recovery-of-trees-from-measures-of-dissimilarity/.
  The normalized centered-sign metric itself is also credited to the earlier
  alignment-free indel literature.

The proposed new combination is the ancestral-mean/mixed-intercept inverse with
the complete lexicographic equality classification and survival-only contraction,
which removes the earlier internal-variance restriction for the intended pure
substitution metric. This is not a claim to be first in the general research area.

## Remaining work

- Extend the result to other insertion-count laws, nonuniform letter composition,
  and useful non-Bernoulli indel models. Zero-variance internal edges are handled
  by the current quotient result.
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
