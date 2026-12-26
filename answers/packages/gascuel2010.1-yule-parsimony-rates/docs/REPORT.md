# Audit of the paper and formalization

The audit concerns the original PR 581 manuscript, *Monotonicity and sharp convergence rates for binary parsimony on a Yule tree*, and raw head `345b306ac5fb48b362082ebbe4ff826aa369b17d`. All four original theorem environments and four proof environments are retained byte for byte. All 16 original Lean targets, including the five original analytic admissions, are now proved. The complete unpublished mathematical answer is **Claimed**; the checked artifact is Verified. No publication-priority claim is made.

## Literal question and source model

Gascuel–Steel, journal Section 2.2, printed p. 128, asks whether root accuracy is monotone decreasing with time on the one-lineage pure-birth Yule tree under a two-state symmetric substitution model. It identifies the equivalent inequality `E <= 2r` and the useful subcritical lower bound. The first-event equations immediately preceding that remark concern correct and incorrect singleton Fitch sets and ties. Time here is `u = birth_rate * t` and `r = substitution_rate / birth_rate`. Fair tie breaking gives accuracy `(1+x)/2`, where `x=S-D`. The submitted transformation of both singleton equations into the bias/tie ODE is proved exactly.

The original `Trajectory` assumes only initial values `x(0)=1`, `E(0)=0`, the probability constraints and the actual two differential equations for nonnegative time. It does not assume any convergence, invariant cone, asymptotic rate, monotonicity, integrability or existence of a prefactor. All these analytic conclusions are derived. There is no change of model or replacement rate oracle. The stochastic branching construction, smooth global existence and identification with the probability trajectory are manuscript arguments, outside the original Lean interface. This boundary does not leave any original Lean target open.

## Claims and dependencies

| Manuscript result | Original Lean targets | Checked scope |
| --- | --- | --- |
| ODE coordinates | `change_variables` | Both exact singleton identities |
| Theorem 1 | `subcritical_constants`, `shifted_field`, `inward_faces`, `tie_acceleration`, `invariant_region`, `positive_tie_derivative`, `accuracy_monotone`, `uniform_subcritical`, `zero_stationary` | Strict finite-time invariants, monotonicity, subcritical bound and zero rate |
| Theorem 2 | `perron_ratio`, `subcritical_rate` | Exact ratio ODE and strictly positive leading constants |
| Theorem 3 | `critical_algebra`, `critical_rate` | Exact critical identities, logarithmic finite correction and both leading limits |
| Theorem 4 | `above_field`, `above_rate` | Explicit positive bias prefactor and all three tie rates |

The library proves the scalar integrating-factor identity, first-contact comparison, exponential forcing estimates and derivative-growth estimates it needs. It uses Mathlib’s proved real differentiation, mean-value, integration, improper-integral, square-root and limit theorems. These are proof dependencies, not new axioms. The whole-library audit includes private/generated declarations and Solution, and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Paper audit and proof route

No false theorem, missing mathematical assumption or changed asymptotic coefficient was found. The informal uniqueness and asymptotic estimates in the submitted paper are expanded as follows. These are formal justifications of its actual argument, with the one approved compensator representation identified explicitly.

For Theorem 1, an integrating factor proves positive bias. A first-contact fence gives `E<1/3`. In the subcritical shifted coordinates, the actual energy `y²+z²`, multiplied by `exp(5u)`, is nondecreasing; its positive initial value excludes hitting the equilibrium vertex. This supplies the uniqueness/nonattainment step used in the manuscript without assuming uniqueness as an oracle. The two actual inward faces then give `y>z>0`. Differentiating the original tie flow gives the manuscript’s forced linear equation for `E′`; its positive forcing proves `E′>0`. Bounded monotone coordinates converge, and a mean-value argument shows that their derivative limits vanish. This identifies the exact equilibria.

For Theorem 2, the actual quotient `q=z/y` is differentiated and its two roots are computed. The equation for `q-q_minus` has positive damping bounded below. Vanishing forcing gives its limit zero. Eventual positive `q` gives exponential decay of `y`; the same convolution estimate gives exponential decay of the ratio error. Hence the derivative of `log y + sigma*u` is absolutely integrable. Exponentiating its finite limit gives a strictly positive prefactor, and multiplication by `q` gives the second original limit.

For Theorem 3, `v=1/3-E`, `R=x^(-2)` and `w=vR` satisfy the exact submitted equations. Damping gives bounded `w` and `w→1/2`; the derivative-growth lemma gives `R/u→1`. Positivity then proves both original leading limits. The weighted error `Q=(u+1)(w-1/2)` satisfies an actual damped equation. Since eventually `R>=u/2`, its forcing is bounded and its damping is bounded below, so `Q` is bounded. This proves the same manuscript estimate `w-1/2=O(1/u)`.

The original paper integrates a correction using `log u` after deriving `R=u+O(log u)`. The formal proof uses the equivalent compensator

`H = R + 2w - u - (log R)/4`, with `H′ = w(w-1/2)/R`.

The proved estimates bound `|H′|` by a constant times `1/u²`, so `H→L`. The exact bridge is

`H - (R-u-(log u)/4) = 2w - (log(R/u))/4 → 1`.

Thus the original constant is **`C=L-1`**, not `L`. This algebraic rearrangement retains the manuscript’s damping, quantitative estimate, exact identity and integrable-remainder route; it avoids an unnecessary separate logarithmic-error estimate. It was explicitly approved by the coordinating reviewer. All original target expressions and quantifiers remain unchanged.

For Theorem 4, `x′=-(delta+v)x` gives `0<x<=exp(-delta*u)`. Actual damped exponential forcing bounds prove integrability of `v`. The logarithmic bias equation and the improper fundamental theorem yield the paper’s explicit constant

`A = exp(- integral_(0,infinity) v) > 0`.

The proof defines `J=exp((3/2)*integral_0^u v)` and derives the actual integrating-factor equation for `N=exp(u)Jv`:

`N′=exp((1-2delta)u) * J * (exp(delta*u)x)^2/2`, with `N(0)=1/3`.

The represented primitive uses `v(max u 0)` solely to avoid imposing negative-time regularity absent from the original assumptions. Its integral equals the literal manuscript integral on nonnegative intervals. Its limit is the actual improper integral, so `J→J_infinity>0`. For `1-2delta>0`, the exponentially rescaled `N` solves the same constant-damping equation and tends to the stated forcing quotient. In the equality case, derivative growth gives `N/u` tending to the forcing constant. In the negative case, `N′` is integrable and nonnegative; `N(0)=1/3` makes its finite limit strictly positive. Division by the positive limit of `J` gives all three exact original constants. These are the manuscript’s growing, constant and summable forcing cases written as actual differential identities.

The original four proof environments have no explicit cross-theorem citation commands. The audit records actual proof-constant routes for all 16 targets; the route receipt separately maps the proved helpers to the corresponding original argument. In particular, it records the critical `L-1` translation and explicit supercritical `A/J` construction. These bridge helpers are proved, not assumptions.

## Fidelity and verification

All **48** original Results/Challenge/Solution headers are byte-identical. Every original shared definition, equation and probability hypothesis is byte-identical and independently copied into Challenge. The only declaration-level compatibility repair is `@[expose]` on the existing noncomputable section in Defs and Challenge, needed under the submitted module system to unfold their identical definition bodies. The raw baseline failure was reproduced first. Local tactic sequencing, an over-eager simplification and an unreachable tactic in already-written proofs were repaired without changing a theorem. The original Lean **4.37.0-rc1**, lakefile, manifest, canonical Comparator, Solution and independent Python checker are byte-preserved. All nine cached dependencies match the original manifest revisions. There is no compiler port.

The full pinned build and fresh batch 3966 passed all 16 target audits. The enforcing whole-library audit checks **302** declarations across **28** library modules plus Solution, using **29** explicit `import all` lines. There are **31** Lean source files including Challenge, Solution and Audit. Challenge’s 16 intentional interface holes are independently matched to the proved Solution; the library has zero admissions or custom axioms. Actual kernel verdicts and their captured exits are in [kernel-verification.json](../checks/kernel-verification.json). The canonical Comparator is preserved; the additional portable override invokes the original-pinned con-ron together with NanoDa and Lean. [Target fidelity](../checks/target-fidelity.json) · [All source hashes](../checks/source-verification.json)

The unchanged independent checker passes 294 exact original-state checks, 900 exact ratio identities, independently integrated coordinate systems and numerical tests of subcritical, critical and all three supercritical prefactors. Numerical checks supplement the analytic proof; they do not supply a hypothesis.

## Literature and scope judgment

The full relevant primary passages were read: Gascuel–Steel journal pp. 127–128, the earlier preprint’s Theorem 2.3, and Li’s Section 2, printed pp. 3–7. The journal explicitly presents monotonicity as a numerical suggestion; the earlier preprint asserts it in the subcritical theorem. Li’s Theorem 2.0.2 gives a subsequent one-lineage subcritical result for `r<1/6`; its phase-portrait proof is credited as prior work. Its Theorem 2.0.3 concerns a two-lineage start, and must not be substituted silently. The present strict all-rate argument is complete independently.

Li alone does not provide a verified complete published answer to the literal all-rate question. This package’s whole-question answer and sharp-rate extensions remain **Claimed**. No complete published all-rate proof or this sharp-rate package was established in the dated bounded search. The separate majority-rule threshold-four result concerns a different estimator. Current catalogue, canonical README and imported provenance screening found PR 581 to be the canonical package; PR 473’s multistate bounds are related but do not duplicate these results. [Primary-source receipt](../checks/source-review.json)

The fresh reader pass checked rate zero, both transition ratios, all positivity and division domains, the one-lineage start, strict versus non-strict time inequalities, the finite critical constant and every rate coefficient. It found no counterexample. A possible follow-up is formal construction of the stochastic Yule–Fitch trajectory and proof that it satisfies this exact analytic interface; that is an extension of the Lean coverage, not an unproved premise added to any submitted target. Publication-priority assessment of the new rates requires a broader literature search.
