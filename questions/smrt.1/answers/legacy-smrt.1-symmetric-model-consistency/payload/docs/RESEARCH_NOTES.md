# Scope, sources, attempts, and review

## Question and priority

`smrt.1` (DeGiorgio–Degnan, 2010) is a longstanding concatenation question:
SMRT-ML consistency beyond CFN. It was selected because three-taxon likelihood
has a tractable topology comparison even when its numerical branch optima are
difficult. The chosen result is an exact, optimization-free topology certificate
for every equal-rates alphabet size. It is partial progress on the full question.

## Established scope

- Actual scaled polynomial likelihood, with the usual equal-rates transition kernel.
- Every global optimum, including zero-edge and infinite-edge limits.
- Arbitrary nonnegative integer pattern counts. Only a unique largest pair count
  and its agreement above `1/q` are required.
- An arbitrary-real-weight log-score version, without claiming attainment for
  signed weights.
- Explicit finite perturbation inequalities and arbitrary nonzero nonnegative
  finite-mixture closure.
- Finite exponential spectral certificates and the stationary-baseline bound.

The manuscript separately derives the implication for equal-rates fitting to
clocklike, stationary, irreducible reversible MSC data. The explicit exponential certificate uses a constant
ancestral pair-coalescence rate within each component. The additional early-component
certificate and the stated coalescent coupling remove that restriction: ancestral
population sizes may differ, provided early coalescence has positive probability
and eventual ancestral coalescence occurs almost surely. Independent loci have a
common generating mixture law and deterministic lengths with
`sum(L_i^2) / sum(L_i)^2 -> 0`. The probability space, reversible-matrix spectral
theorem, MSC marginal law, weak law and rooted-triple assembly are not Lean
formalizations in this package. That boundary is stated in the paper and metadata.

## Source audit (29 November 2026)

1. DeGiorgio and Degnan, *Fast and Consistent Estimation of Species Trees Using
   Supermatrix Rooted Triples*, MBE 27 (2010), 552–569.
   DOI: https://doi.org/10.1093/molbev/msp250 . Full primary text:
   https://pmc.ncbi.nlm.nih.gov/articles/PMC2877557/ . Read the assumptions,
   Lemma 2 proof, Discussion, and Appendix. The proved model is CFN with a clock
   and constant ancestral theta; more complex models are explicitly proposed.

2. Jiao, Flouri, Rannala and Yang, *The Impact of Cross-Species Gene Flow on
   Species Tree Estimation*, Systematic Biology 69 (2020), 830–847.
   DOI: https://doi.org/10.1093/sysbio/syaa001 . Primary accepted manuscript:
   https://discovery.ucl.ac.uk/id/eprint/10089778/1/2020JiaoIMMSci.pdf .
   Page 13 explicitly gives the JC largest-count topology rule and credits
   Yang (1994, 2000). Accordingly this package makes no priority claim for
   the JC count rule or for eliminating its topology optimization.

3. Chor, Hendy and Snir, *Maximum Likelihood Jukes–Cantor Triplets: Analytic
   Solutions*, MBE 23 (2006), 626–632.
   https://doi.org/10.1093/molbev/msj069 . Primary indexed text gives the
   clock-constrained five-class polynomial spectrum and the algebraic
   branch-optimization problem. This is different from classifying topology.

4. Zhu and Yang analyze pooled-count concatenation under the clocklike JC
   multispecies coalescent, including its large-locus error. They explicitly
   identify the largest-count rule as prior work and discuss saturation ties.
   [Zhu and Yang (2021)](https://doi.org/10.1093/molbev/msab009)

5. Alonso and Alvarez, *A computation of maximum likelihood for 4-states-triplets
   under Jukes–Cantor and MC*, Maple Transactions 6(1), 2026.
   https://doi.org/10.5206/mt.v6i1.24152 ; primary preprint:
   https://arxiv.org/html/2601.15517v1 . This studies uniqueness of the numerical
   optimum on a specified parameter region; that result is not claimed here.

No published source located in this search was used to claim first priority for
the all-q formulation. The contribution is the stated unified proof and formal
package; the JC specialization is explicitly credited.

## Attempts and decisions

- **Permutation comparison:** successful. Its exact score difference needs no
  symmetry assumption on the data, only the fitted equal-rates model.
- **Interior star:** successful. The balanced perturbation `(s+h,s-2h)` leaves
  the same-state and all-distinct probabilities stationary to first order.
- **Saturation:** a second-derivative approach was replaced by a stronger
  first-derivative test on `b=0,a=sqrt(u)`. It only needs the selected pair to
  exceed the random-agreement baseline.
- **Zero counts:** an initial positive-count restriction was removed. A wrong
  zero-pendant-edge candidate has zero likelihood as soon as the winning pair
  count is positive, already implied by its strict ordering.
- **Unequal ancestral population sizes:** the coordinating agent identified that
  early sister-pair coalescence plus a common ancestral tail is enough. The
  `early_component_favours` certificate was added, and the paper supplies the
  sampling-consistency coupling outside the Lean probability scope.
- **GTR fitting:** deferred. The topology permutation changes more than the
  two equal-state classes, so the scalar ordering identity no longer applies.
  Pairwise agreement order alone has not been asserted to settle GTR-fit KL
  projection. Do not remove this open boundary in a later revision without a
  new likelihood argument.
- **Model misspecification:** symmetric fitting to reversible generating data
  is covered by the explicit spectral pair-marginal calculation, together with
  the separately identified probability background.

## Source review

The mathematical proof was checked against sparse counts, saturated and star
boundaries, the clock constraint, and the distinction between pairwise ordering
and likelihood optimization. The Lean development uses those same four
polynomials and parameter domain; its main result is not an assumption about
an abstract objective. The independent checks contract the actual hidden-state
transition matrices, normalize all pattern probabilities, and exhibit rational
improvement witnesses. Target statements and definitions are synchronized by
`lean/scripts/sync_submission.py`.

A second research agent independently reviewed the complete likelihood and
boundary argument against the paper, and checked the pinned Mathlib signatures
for the main analytic and compactness steps. That review found a left/right
positivity-lemma mismatch in the positive-derivative improvement argument; it
was corrected before packaging. The coordinating agent independently reviewed
the early-component extension and visually inspected all seven rendered pages
of the final PDF: no clipping or unresolved references were found.

A subsequent import-context audit found that the definitions using real logarithms
and exponentials needed an explicit `noncomputable section`. This was added and
closed in `Defs.lean`; finite-sum notation now explicitly opens `BigOperators`
in every module that uses it, including both independent submission modules.
The regeneration script checks these declaration-context requirements as well
as the existing source correspondence. This fixes source setup without changing
any mathematical definition, theorem statement, or paper content.

The pinned build passed all 15 original targets. Sandboxed Comparator accepted
the independently exported modules with the shipped configuration and both Lean
and NanoDa. The enforcing audit checked 159 declarations. The refreshed
manuscript was built with Tectonic and rendered with Poppler.
