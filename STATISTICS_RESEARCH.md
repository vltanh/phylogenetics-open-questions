# Statistics research pass — 29 November 2026

Three agents worked in parallel on long-standing theoretical questions from the statistics hub of [`questions.tsv`](questions.tsv). The catalogue is at the repository root in this checkout; the requested reference layout is [`fischer2025-perfect.3-fixing-taxon-extremum/`](fischer2025-perfect.3-fixing-taxon-extremum/).

## Selection and priority

| Priority | Question | Reason to tackle it | Outcome of this pass |
| --- | --- | --- | --- |
| 1 | [Janson–Mossel (2004), `janson2004.2`](janson2004.2-erasure-information-basin/) | Oldest selected question; removing forbidden-transition restrictions would extend a broad reconstruction criterion. Finite posterior algebra offered a tractable entry point. | Global chi-square tensorization with a quadratic remainder, actual tree experiments, an explicit erasure basin, and an exact rational certificate checker. **Partial:** the full nonreversible eigenvalue criterion remains open here. |
| 2 | [Fischer–Thatte (2010), `fischer2010.1`](fischer2010.1-binary-ncm-conflict/) | A small exact construction could settle whether bounded binary NCM likelihood can reject every most-parsimonious tree. | **Claimed complete answer:** seven sites suffice at `u=1/8`; a uniform construction works for every `0<u<1−1/√2`, against all 26 resolved and unresolved five-taxon topologies. |
| 3 | [Lambert–Stadler (2013), `lambert2013.1`](lambert2013.1-kingman-mixture-obstruction/) | A moment obstruction could rule out an entire proposed sampling representation, beyond isolated sample sizes. | **Claimed complete mathematical answer:** every `n≥3` fails, strengthened to exclusion of arbitrary mixtures of iid node ages. The remaining Lean interpretation boundary is described below. |

The first two complete answers are recorded as **claimed**, not as published or externally verified resolutions. Targeted primary-source searches established the original questions and relevant later work; absence of another solution was not exhaustively certified.

## Results and usable outputs

**Binary strict conflict.** Write `χij` for the character with state 1 on taxa `i,j`. The family `(χ12,χ14,χ24)^N χ34` has a unique MP tree with cherries `12,34`. The tree with cherries `12,35` has an explicitly attained likelihood divided by the MP tree's exact maximum equal to `u[2(1−u)²]^(2N+1)`. At `u=1/8, N=2`, the ratio is `282475249/268435456 > 1`, while the parsimony scores are 11 and 12. [`checks/construct.py`](fischer2010.1-binary-ncm-conflict/checks/construct.py) finds the smallest successful `N` in this family using exact rational arithmetic and emits the alignment, with optional FASTA output.

**Kingman mixture obstruction.** Two distinct uniformly chosen internal node ages have strictly negative covariance for every `n≥3`; the three-tip value is `−5/36`. Conditional iid sampling has nonnegative pair covariance. The draft proves an all-size induction and a sharp cross-moment gap. Lean constructs the finite age lists, derives their integral recursions, proves the sign and gap, and now derives all needed moment and integrability conditions from actual Mathlib exponential `HasLaw` hypotheses and mutual `iIndepFun` independence. The conditional-kernel/equality-in-law interpretation and explicit uniform-index random variables remain prose; no full distribution-level Lean theorem is claimed.

**Information inequality.** For arbitrary finite experiments with positive prior `π` and `L≥max_i 1/π_i`, the draft proves `D(E⋆F)≤D(E)+D(F)+7L²D(E)D(F)`, including zero joint normalizers. It constructs Markov composition and regular-tree broadcasting and derives a finite erasure-decay certificate. [`checks/certify.py`](janson2004.2-erasure-information-basin/checks/certify.py) checks rational matrix, positive-semidefiniteness and scalar basin conditions without floating-point eigenvalue calculations. The shipped three-colouring certificate gives `TV²≤(3/1000)(3/4)^n`. The finite Lean theorem assumes an explicit mean-zero quadratic contraction; its reversible spectral interpretation is explained in the paper.

## Verification and submission status

Every question directory contains a manuscript PDF and LaTeX source, Lean source with paper-to-declaration correspondence, pinned dependencies, a Palomar Challenge/Solution pair, Comparator configuration, `formalization.yaml`, an axiom-audit script, and independent checks. Packages follow the reference layout and are prepared for submission; none has been submitted to Palomar.

The requested workflow omits Lean compilation. Accordingly all three packages are labelled **source-audited, uncompiled**. Proof source and Solution files contain no `sorry`, `admit`, custom axioms or `native_decide`; intentional holes occur only in Challenges. Exact statement matching and metadata-schema checks are separate from a kernel check. Lean, Comparator and NanoDa execution remain pending.

Completed checks include exact enumeration of all 26 five-taxon topologies, direct exponential-gap moments for `n=3,…,60` plus symbolic induction identities, and 1,421 finite-experiment pairs including 802 with a zero normalizer. Agents independently reviewed one another's mathematics and selected pinned Mathlib APIs. Manuscript PDFs were rendered and visually inspected. Finite calculations corroborate the general arguments; the universal claims use the supplied proof scripts and mathematical inductions.

## Stopped branches and next work

1. **Finish the general `janson2004.2` criterion.** A nonnormal transition matrix can have a weighted singular norm exceeding its spectral radius. A proposed route is tensorization for an adapted positive quadratic form followed by a Lyapunov-norm construction. Both steps remain to be proved. The current note is useful without assuming either step. Gu and Polyanskiy's known symmetric-channel work is credited, and [Gu's research page](https://sevenkplus.com/research.html) lists related work in preparation whose contents were unavailable.
2. **Strengthen the binary range.** The near-`1/2` question `fischer2010.2` remains open here. The next tractable target is a complete five-taxon single-site likelihood classification, then larger taxon sets if needed. No minimality claim is made for seven sites.
3. **Finish the distribution-level Kingman encoding.** Formalize the conditional-iid-kernel and equality-in-law bridge to the excluded moments. The manuscript supplies that probability argument; the present Lean result already derives its Kingman side from exponential laws and independence.
4. **Avoid duplicate work.** `janson2004.3` was passed over after finding an overlapping [existing PR #9](https://github.com/vltanh/phylogenetics-open-questions/pull/9).
5. **Review population-dynamics novelty before proceeding.** `bhatnagar2011.1` was deferred after finding Mariana Olvera-Cravioto, *Convergence of the population dynamics algorithm in the Wasserstein metric*, Electronic Journal of Probability 24 (2019), no. 61, [doi:10.1214/19-EJP315](https://doi.org/10.1214/19-EJP315). Applicability to the precise weighted posterior estimator was not established, so this pass does not mark that question solved.

The index updates concern only the three selected questions and their new drafts. Original-paper authors were not contacted, and no human endorsement or exhaustive novelty review is claimed.
