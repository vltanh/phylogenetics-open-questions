# ILS continuation: finite sampling, branch lengths, and error correction

Date: 2026-11-29. This batch follows [PR #36](https://github.com/vltanh/phylogenetics-open-questions/pull/36) and uses the current root-level `questions.tsv` and Fischer reference layout. Each selected question has its own directory and commit.

## Selection and priorities

Three agents developed separate tracks in parallel. Selection favored older questions with a concrete finite model and a result that extends beyond an isolated example. The repository and active PRs were screened before assignment, and the overlap check was refreshed through PR #42. In particular, this batch does not repeat the clade-uncertainty, sampling-balanced STAR, and iMAC work in #36, or the earlier root-only reconciliation and clade-invariant work.

| Priority | Question | Why this route | Delivered scope |
| --- | --- | --- | --- |
| 1 | `glass.1` (2010) | The original finite allele-versus-locus comparison has an exact competing-event formulation on a triple. | Arbitrary finite allele-count vectors and locus counts; polynomial arithmetic evaluation; a sharp cubic boundary and exact equal-budget reversal. |
| 2 | `allman2011-clades.4` (2011) | A structured family isolates the inverse question while allowing arbitrarily many unknown lengths. | Exactly one raw clade marginal per length identifies all parameters of an anchored cherry star, with an explicit global inverse-error bound. |
| 3 | `gorecki2012-deep.2` (2012) | Existing all-root DC summaries can be reused across local gene corrections. | All one-NNI neighbors and one optimal root for each in a linear sweep, with a practical exact-integer prototype. |

All three broad catalogue questions remain **partial**; the draft index records **Draft** review status. No entry is marked published-solved or kernel-verified.

## Results and limits

### GLASS finite sampling

Directory: [glass.1-finite-sampling-design](../../drafts/glass.1-finite-sampling-design/README.md).

The evaluator tracks the first interspecific coalescence at each locus. A constructive triangular recurrence produces the survival and two cause-density spectra for every positive three-colour count. A marked polynomial product combines arbitrarily many loci without constructing their joint count-state space. Integer exponents permit convolution and exact coefficient integration, including signed coefficients.

For locus sizes `N_l`, count-grid sizes `C_l = a_l b_l c_l`, and `D = sum_l binom(N_l,2)`, the implementation analysis gives `O(sum_l C_l N_l + D²)` arithmetic operations, hence `O(M⁴)` for total sampled lineages `M`. There is no bit-complexity or certified floating-point claim.

With equal population sizes, let `x = exp(-t0)` and `y = exp(-tau)`. At `y = 1/2`, the difference between the error for one locus with two alleles per species and two loci with one allele per species is

\[
\frac{2x^3+83x^2-4080x+2880}{17280}.
\]

Its unique zero in `[0,1]` lies between `179/250` and `717/1000`. Both strict design preferences occur at positive branch lengths:

\[
\frac{6641}{45000}=F(4/5,1/2)<\frac16
<F(1/2,1/2)=\frac{1247}{5760}.
\]

This is a rooted-triple, exactly observed coalescence-time result with a common root clock. General species trees, estimated times, unrestricted design optimization, and heterogeneous root rates remain outside the result. The finite algebra is formalized in the Lean draft; CTMC/MSC probability semantics and sampling consistency are cited interfaces.

Prior art is essential: [Rosenberg (2002)](https://doi.org/10.1006/tpbi.2001.1568) already gives arbitrary-sample one-locus triple calculations and the adverse-outgroup phenomenon; [Jewett–Rosenberg (2012)](https://doi.org/10.1089/cmb.2011.0231) gives two-species waiting laws; [Roch (2013)](https://psb.stanford.edu/psb-online/proceedings/psb13/roch.pdf) gives the one-allele multilocus benchmark. The proposed contribution is the arbitrary-locus topology calculation and explicit finite-budget boundary.

### Clade-marginal branch-length recovery

Directory: [allman2011-clades.4-branch-length-recovery](../../drafts/allman2011-clades.4-branch-length-recovery/README.md).

There are `r >= 1` cherries and `s >= 1` singleton anchors at one root. For each cherry choose one tip and observe the probability that its complement is a gene clade. With `x_i = exp(-t_i)`, these `r` raw probabilities form `Q(x)`. A counted Kingman root recurrence gives `w(K)=2/[K(K-1)]`. Independent pre-root cherry states then give a concrete finite Bernoulli mixture.

The strengthened result is global on the closed cube, including all finite-model boundary faces:

\[
\|Q(x)-Q(y)\|_1\ge
\frac{2s}{n(n-1)(n-2)}\|x-y\|_1,
\qquad n=2r+s.
\]

The proof derives the signs and lower bounds of every subset-sum coordinate difference, then telescopes finite coordinate replacements. It needs neither an assumed injective map nor a local differential argument. The final paper no longer requires an extra anchor-deletion marginal for identifiability. A candidate inverse receives an explicit error certificate from its forward residual. The calculator includes an exact rational forward evaluation and residual mode.

When `r+s>2`, the root is a polytomy or a zero-length resolution. An equivalent interpretation uses two sampled individuals in some populations of a star species tree. The original conjecture for arbitrary positive-length binary species trees remains open. The `s=0` case, a proved globally convergent contraction algorithm, and positive subtrees above the cherries are recorded as further directions. Uniform conditioning is proved for `exp(-t)`, not for arbitrarily long `t`.

The original [Allman–Degnan–Rhodes question](https://doi.org/10.1016/j.jtbi.2011.08.006) and [general forward monophyly calculations](https://pmc.ncbi.nlm.nih.gov/articles/PMC4961160/) are credited. The continuous-time MSC construction is outside the finite Lean model; the root counting, incompatibility, mixture algebra, and inverse theorem are represented directly.

### Unrooted gene-tree error correction

Directory: [gorecki2012-deep.2-error-correction](../../drafts/gorecki2012-deep.2-error-correction/README.md).

Around an original internal edge, four arbitrary-size arms supply four old directional root minima. Changing an arm's exterior while preserving its label set shifts every rooting cost in that arm by one common exterior-cost difference. The optimum for each NNI neighbor is therefore the minimum of five explicit values: its new central root and the four shifted arm minima. Attachment edges are included, and moved attachment witnesses are remapped.

After species LCA preprocessing, every neighbor score and one attaining root are obtained in `O(n)` time and space. The exact query count for `w` allowed edges is `5n-9+14w`. The prototype's sparse-table preprocessing gives an actual total bound `O(m log m+n)`. Missing species, repeated gene labels, weak-edge masks, and penalties are supported. Enumerating every optimal root is not claimed to have linear output size.

The Lean draft uses literal binary trees, recursive edge-root lists, and literal species LCA paths. It proves attained minima, exterior replacement, the oracle, normalization and finite penalized selection. Full Python/graph refinement, the running-time semantics, and the standard MRCA/coalescent-history bridge are outside the formal claims. The species tree is fixed, and only one NNI is optimized exactly.

The [original DC rooting algorithm](https://doi.org/10.1007/978-3-642-32241-9_45), [duplication/loss correction and rooting](https://doi.org/10.1186/1471-2105-13-S10-S14), [rooted SPR/TBR correction](https://doi.org/10.1186/1471-2105-13-S10-S11), and [species-tree NNI search](https://doi.org/10.1007/978-3-642-30191-9_11) are close antecedents. The candidate extension is the explicit DC gene-correction oracle; publication-level priority has not been established.

## Stopped tracks

- **`bayzid2012.2`: incomplete-gene iGTP objective.** The [2018 Bayzid–Warnow paper](https://doi.org/10.1186/s13015-017-0120-1), standard-loss discussion and Theorem 7, already contains the relevant restricted-species-tree loss identity. Presenting that algebra as new would be incorrect. The public [iGTP repository](https://github.com/CompBioTeam/iGTP) offers historical source by request, so the exact software-specific conjecture was not certified. Its catalogue row is unchanged, and the agent pivoted to error correction.
- **`zhang2011.1`: same-leaf-set MDC hardness.** A preliminary reduction review did not produce a complete gap-preserving construction. No hardness theorem or package is claimed; the original question remains open in this batch.

## Evidence and submission status

The packages contain TeX/PDF papers, pinned Lean projects, independent theorem-free Challenge definitions, same-signature Solutions, Comparator policy, official v0.4 metadata, independent computational checks, source-review records, and reproducible submission archives with per-file hashes. The numbered paper results have explicit Lean correspondences.

Validation distinguishes mathematical source review, finite computational checks, package consistency, and machine verification. The first three were performed. **Lean elaboration/compilation, kernel/axiom audits, Comparator, and NanoDa were not run.** Intentional Challenge holes are separate from the supplied proof libraries and Solutions. No external Palomar submission, acceptance, original-author endorsement, or human peer review is claimed. Each package records its exact checks and unresolved formal boundaries.
