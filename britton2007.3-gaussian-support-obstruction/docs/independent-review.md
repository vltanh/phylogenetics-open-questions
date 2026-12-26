# Independent audit: britton2007.3

Status: the exact finite CFN witness is mathematically sound; it is a Partial certificate for a phenomenon already numerically observed, not a solution of the original Gaussian reparameterization question.

## Scope from the original

Question .3 asks to justify approximate normality after continuously reparameterizing topology and lengths into symmetric regions (Britton et al. 2007, section 5.1, DOI 10.1093/imammb/dqm008). The source assumes ML and Bayesian inference select the same topology. Its section 4 explicitly permits exponential branch-length priors. Its change from branch-length integration to Euclidean dy needs a measure/Jacobian justification; density normality alone is coordinate dependent.

Full source: https://staff.math.su.se/tom.britton/papers/dqm008v1.pdf

Crucial novelty limitation: the source itself reports failures of mrpl < BPP in Tables 1 and 2. At n=100, mean prior branch length .1, the inequality holds only 3/5 times; at n=1000, mean .004 and .010, it holds 7/8 and 5/6 times. Thus existence of finite-sample reversals was already empirically known in the original. The potential contribution is an exact, rational, full-support certificate with a common unique winner and a proper equal prior, together with exact quantitative approximation obstructions.

## Independently checked witness

CFN quartet with known pendant fidelities a=1/sqrt(5), internal fidelity x in [0,1]. The uniform x prior is the Exp(2) prior on genetic branch length t where x=exp(-2t). Topology priors are equal.

For split12|34, a raw pattern with signs s_i has probability
[1 + a^2(s1*s2+s3*s4) + a^2*x(s1*s3+s1*s4+s2*s3+s2*s4) + a^4*s1*s2*s3*s4]/16.
This gives constants A=(9+5x)/100, concordant split B=(9-5x)/100, other informative C=4/100, singletons D=6/100. They normalize as 2A+2B+4C+8D=1.

At x=1/5, exact counts per 50 are each constant 5, each concordant split 4, each other informative 2, and each singleton 3. The true law is strictly positive and equals the empirical distribution.

Dropping a common factor:
L1=(9+5x)^10*(9-5x)^8*4^8;
L2=L3=(9+5x)^10*(9-5x)^4*4^12.

The unique within-topology modes are x1=1/5 and x2=27/35. Independent exact symbolic integration confirms
P1=10995116277760000000000;
P2=982550754314370479554560000000000/678223072849;
M1=341754296513233838738571264/46189;
M2=3236057482560139593515008/3003.

Normalized profile max = 86812553324672/109689345779633 = .791440159549126...
Normalized marginal max = 109509891155668802086029/141408284919918224959117 = .774423444974854...
Both have topology1 as unique maximizer. The negative second log derivatives are I1=45/8 and I2=1715/324; I1/I2=729/686.

The finite exact result by itself does not refute local asymptotic Gaussianity, the unrestricted five-edge quartet model, or the BPP-vs-bootstrap comparison. Claims must state these limits.

## Closest prior literature inspected

1. Svennblad et al. 2006, DOI 10.1080/10635150500481648. Full source https://staff.math.su.se/tom.britton/papers/s9.pdf . A four-taxon JC example shows tied profile likelihoods but unequal marginal likelihoods, hence estimators may differ. Broad ML/Bayesian divergence is prior; our same unique winner is a narrower property.
2. Kolaczkowski and Thornton 2007, DOI 10.1093/molbev/msm141. Full source https://www2.gwu.edu/~clade/bisc%20207/Kolaczkowski%20%26Thornton%20Brabch%20lenght%20Bayesian%202007.pdf . Simulations compare integrated posteriors with normalized fixed-ML likelihoods (empirical Bayes). Their branch-length pattern affects the direction of support changes; inverse-Felsenstein cases reduce posterior while still recovering the true tree. No exact rational certificate found in this source.

Searches across both web search engines included exact title + counterexample, DOI + criticism/normality, Britton+profile+marginal+inequality, and relative profile likelihood + phylogenetic. No published exact version of this 50-site certificate located; this is a search finding, not a proof of novelty.

## Repository exclusion audit

All 286 PRs, 307 branch roots, and 96 family rows were screened. britton2007.3 has no exact prior branch/PR artifact. PR178 concerns .2 bootstrap calibration on a known-pendant CFN model and explicitly leaves Bayesian comparison out of scope. Reusing the same model is acceptable only for the distinct marginal/profile result, while crediting related repository work.

## Robust interval source review

Reviewed `RobustDefs.lean` and `Robust.lean` by source inspection, not compilation. Actual interval integrals are linked to finite polynomial antiderivatives using the fundamental theorem of calculus. The positive 19-term Bernstein expansion covers v in [51/100,1], and the support inequality requires v<1 so the competitor factor remains positive. The exact coefficient identity is independently checked by the root script.

Pinned Mathlib source signatures independently checked: `HasDerivAt.fun_sum` in Deriv/Add; constant/power derivative combinators in Deriv/Mul; `intervalIntegral.integral_eq_sub_of_hasDerivAt` in FundThmCalculus; `intervalIntegral.integral_pos` in IntervalIntegral/Basic; and `Finset.sum_pos'` in Order/BigOperators/Group/Finset. No mismatch found. Remaining tactic/elaboration risk is explicitly untested, as compilation was excluded.

The interval model uses the same observed counts at every known pendant parameter. Exact empirical=true probabilities is only asserted for the distinguished v=5/9 example, not the whole interval. q>=3/17 maps to v=4q/(1+q)^2>=51/100 for q<1.

Flag sent to root: the initial robust support theorem only compares topology0's displayed values. To claim maxima of supports across topologies throughout the interval, prove that topology0 remains unique winner. Pointwise likelihood domination supplies that proof; root is handling it.

Reviewed initial file hashes:
- RobustDefs.lean: `e07508b9f30d480e0501c2860474de516832b8ba107349c8afe2ffcd382b42da`
- Robust.lean: `d7cbdbe265af8bdd1b4ed9f7fa0ead97e0bc8461301cef7e98464b37b97b32dc`

## Final manuscript correspondence review

Full docs/paper.tex read after the continuum and approximation additions. All seven numbered statements agree with the canonical Lean mathematical scope: CFN probability table; weighted peak bound and modes; exact integrated masses; exact finite supports and >17/1000 gap; Bernstein sign certificate; continuum reversal with the same unique winner; and the four-value 2.5% product-order obstruction.

The initial winner gap is resolved by Family.lean, which proves pointwise weak/strict likelihood dominance, integrates it, and combines it with actual peak bounds. The only concrete source elaboration issue found was an unconstrained implicit s in two `kernel_positive` calls; both now explicitly set s:=4. Pinned Mathlib `pow_le_pow_left₀` and `pow_lt_pow_left₀` signatures were checked and match the argument order used.

The paper correctly restricts exact empirical=generating frequencies to q=x=1/5 and keeps observed data fixed over the continuum. It credits original numerical counterexamples and preserves the original Gaussian/asymptotic question as open. No new mathematical issue found. Suggested only clarifying that source simulations use four-state JC with all branch lengths unknown and that the large rational winning margins remain strict under 2.5% approximation.

Latest reviewed file hashes:
- docs/paper.tex: `407da41b5e9c36f000b83f6f580b6c2742c4cc92f2afeca6d4e1639193f05de1`
- lean/GaussianSupport/Family.lean: `b77fea95f233c65c46c5e873fa47dea2c43b0d5cccc2db0c4b1858972bd4606b`
- lean/GaussianSupport/Obstruction.lean: `9b27c2bd6049a75ef79571b90f176fba29b3224f3198f2f229032af7147d8850`
- lean/GaussianSupport/Main.lean: `cc8300e9c342dd9d53224b7b4f4ff0a74fc2c796e76bd55fa8d873e91310bf7c`


## Final packaging note

The review above records the versions examined during development. The final package incorporates the reported small corrections (explicit parameters and zero-branch convention where relevant), typography fixes, and robust optional numeric display. Final-file hashes are recorded in `MANIFEST.sha256`. Both six-page PDFs were rebuilt and every page visually inspected; neither has overfull boxes or unresolved references. Lean compilation, kernel verification and Comparator remain unexecuted.
