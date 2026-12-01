# An exact genus-size law after independent extinction and recovery

**Research draft.** The pinned Lean build and local axiom audit passed for the seven algebraic targets.
Catalogue question: yule1925.3, Yule (1925), Section IV, p. 60.

## Abstract

Yule asked for the genus-size distribution after a catastrophe in which species survive independently, followed by renewed evolution. We obtain the exact generating function and every probability for the normalized expected genus counts at any finite time, and for any finite sequence of such catastrophes. The update is a weighted affine pushforward of a mixture of geometric laws, plus a newborn-genus measure. The formula requires no simulation or assumption of a stationary size distribution. This answers the question for the expected-frequency convention of Yule's original two-level pure-birth model.

## 1. Model and definitions

Each extant genus independently gives birth to a new monotypic genus at rate g ≥ 0, leaving the parent genus unchanged. Each species independently gives birth to a species within its own genus at rate s ≥ 0. At a catastrophe each species independently survives with probability p in [0,1]; a genus is removed if no species survive. Between catastrophes there is no background mortality. The model is Yule's original per-genus, not per-species, generic birth rate. See Lambert (2025), Remark 3.3.

Let x ≥ 0 denote the odds of a positive geometric variable: its PGF is

    H_x(z) = z / (1 + x(1-z)),   0 ≤ z ≤ 1,
    P_x(n) = (1/(1+x)) (x/(1+x))^(n-1),  n ≥ 1.

Use the convention 0^0 = 1. A monotypic genus growing for a duration a has odds x(a)=exp(sa)-1 by the classical pure-birth distribution. Let L be a finite nonnegative measure on the nonnegative odds, writing L(f) for its integral against f. The expected number of extant genera of size n is L(P_x(n)); F(z)=L(H_x(z)) is its unnormalized expected-count PGF. The total expected number is L(1); the probability distribution in this paper is the expected counts divided by expected total, not the expected within-realization fraction conditional on nonextinction. This is the convention used by Yule's expected frequency calculation. It also has an interpretation by size-biased sampling of whole populations by their genus count.

Starting with N0 monotypic genera and evolving for finite T, the initial measure is

    L_T(f) = N0 f(x(T)) + N0 ∫_0^T g exp(g(T-a)) f(x(a)) da.      (1)

Indeed the expected number of genera at time b is N0 exp(gb) by the pure-birth expectation equation; new genera of age a at T were born at T-a. The expected total is N0 exp(gT). The formula includes the primordial genera, rather than assuming an infinite-age approximation.

## 2. Exact geometric identities

**Lemma 1 (range).** For x ≥ 0 and z in [0,1], H_x(z) lies in [0,1].

Proof: D=1+x(1-z) ≥ 1 and 0 ≤ z ≤ 1, hence 0 ≤ z/D ≤ 1.

**Lemma 2 (thinning).** For p,z in [0,1] and x ≥ 0, define w_p(x)=p(1+x)/(1+px). Then

    H_x(1-p+pz) - H_x(1-p) = w_p(x) H_{px}(z).                  (2)

Proof: substitute the rational definition and clear the positive denominators. More explicitly both sides equal p(1+x)z/[(1+px)(1+px(1-z))]. Binomial thinning substitutes 1-p+pz in the PGF; subtracting its value at zero removes extinct genera. At z=1 the identity gives the survival probability w_p(x). Conditional on survival, the remaining size is geometric with odds px. At p=0 the unnormalized identity still holds.

**Lemma 3 (growth composition).** For x,y ≥ 0 and z in [0,1],

    H_x(H_y(z)) = H_{x+y+xy}(z).

Proof: with D=1+y(1-z), the denominator product D(1+x(1-H_y(z))) is 1+(x+y+xy)(1-z). This follows by expanding and using D H_y(z)=z.

**Theorem 1 (single-cohort recurrence).** With p,z in [0,1] and x,y ≥ 0, define A(p,x,y)=px+y+pxy. Then

    H_x(1-p+pH_y(z)) - H_x(1-p) = w_p(x) H_{A(p,x,y)}(z).       (3)

Proof: apply Lemma 2 at H_y(z), which belongs to [0,1] by Lemma 1, then apply Lemma 3 to odds px and y. A(p,x,y) ≥ 0. Here y=exp(su)-1 for a recovery interval u; each surviving species has independent geometric descendants after u, so growth substitutes H_y into the thinned PGF.

## 3. Exact law for all genera

Let u ≥ 0 be the recovery duration and define the newborn measure per surviving genus

    B_u(f)=∫_0^u g exp(g(u-a)) f(x(a)) da.

Its total mass is exp(gu)-1 (including the case g=0). Every surviving old genus starts a genus pure-birth process, so the expected number of newborn genera of age a is g exp(g(u-a)) da per survivor. Linearity of conditional expectation gives this formula even when the number of survivors is random.

Let R=L(w_p). Define the recovery measure, on any bounded measurable test function f, by

    M(f)=L(w_p(x) f(A(p,x,y))) + R B_u(f).                      (4)

The first term is the weighted pushforward of the old odds measure and the second term is the contribution of new genera. It is a finite nonnegative measure. In the following algebraic theorems B may be any newborn measure (not necessarily B_u); the Lean statements use functional notation and require subtraction-linearity of L only at the displayed two bounded kernels.

**Theorem 2 (all-cohort PGF).** For p,z in [0,1] and y ≥ 0,

    M(H_x(z)) =
      L(H_x(1-p+pH_y(z))) - L(H_x(1-p)) + R B(H_x(z)).         (5)

Proof: integrate Theorem 1 against L and use linearity of the integral for the two bounded functions, then add the second term in (4).

**Theorem 3 (total mass).**

    M(1) = R(1+B(1)).

Proof: substitute f=1 into (4) and factor R. In the original model this is R exp(gu).

**Corollary 4 (normalized expected frequency).** If R>0, the normalized PGF is

    M(H_x(z))/M(1) =
      [F(1-p+pH_y(z))-F(1-p)+R B_u(H_x(z))]/[R exp(gu)].       (6)

Proof: divide the identity of Theorem 2 by the identity of Theorem 3. If R=0 the unnormalized law is identically zero, so there is no normalized distribution. In particular the endpoint p=0 is not assigned a spurious positive-genus law.

To evaluate each individual probability rather than extract coefficients numerically, take the test function f(x)=P_x(n) in (4). Explicitly, for n ≥ 1,

    q_n =
     [∫ w_p(x) P_{px+y+pxy}(n) dL(x)
       + R ∫_0^u g exp(g(u-a)) P_{exp(sa)-1}(n) da]
     / [R exp(gu)].                                         (7)

The probabilities sum to one by nonnegativity, Tonelli's theorem, the geometric series, and Theorem 3. Equation (7), with (1), is the requested finite-time post-catastrophe distribution for all T,u,g,s,p in the model, whenever a surviving population has positive expected mass. It also applies to any finite initial mixture, and to the limiting Yule distribution by taking the initial odds distribution with density (g/s)(1+x)^(-1-g/s) when g,s>0. All integrands for probabilities are bounded. This latter case is a normalized initial cohort measure, not an infinite expected population.

## 4. Strengthening and implementation

For any finite list of events (p_i,u_i), recursively replace L by M in (4) and set y_i=exp(s u_i)-1. Induction gives the distribution at every event because the state is again a finite nonnegative measure and each step has exactly the same probabilistic interpretation. The recurrence also allows rates to vary between epochs. It is exact for all genus sizes, not a fixed-size enumeration. For a finite input measure of K atoms, the old part requires K weighted affine transformations; the newborn age integrals are one-dimensional. Formula (7) supplies a deterministic quadrature algorithm; no numerical error bound for a specific quadrature rule is asserted.

The model concerns normalized expected frequencies, not a joint law for realized genus counts, the law of a uniformly sampled genus in a population sampled without size bias, extinction mechanisms correlated across species, or empirical estimation of g,s,p. The distinct fitting question yule1925.2 is not claimed in this package.

## 5. Literature and novelty limits

* Yule, G. U. (1925). A Mathematical Theory of Evolution, Based on the Conclusions of Dr. J. C. Willis, F.R.S. Phil. Trans. R. Soc. B 213, 21–87. DOI: 10.1098/rstb.1925.0002. Section IV, pp. 59–60 describes independent species survival and asks for the distribution after renewed evolution.
* Reed, W. J. and Hughes, B. D. (2007). Theoretical size distribution of fossil taxa: analysis of a null model. Theor. Biol. Med. Model. 4:12. DOI: 10.1186/1742-4682-4-12. They solve related fossil-taxon distributions, assuming radical speciation proportional to species count and treating total lineage destruction in the cataclysmic model. Their concluding discussion identifies partial within-genus extinctions as a distinct extension. We do not claim their results as new.
* Lambert, A. (2025). Ages, sizes and (trees within) trees of taxa and of urns, from Yule to today. Phil. Trans. R. Soc. B 380:20230305. DOI: 10.1098/rstb.2023.0305. Gives the classical limiting genus-size law and modern two-level framework, including background extinction. The present finite-time independent-thinning recurrence uses Yule's per-genus birth mechanism.

Searches for Yule 1925 catastrophe, post-cataclysmic genus-size distribution, independent species survival, and binomial thinning did not locate the exact recurrence in this scope. This is a novelty assessment, not a proof of priority.

## 6. Formalization and verification boundary

The named algebraic lemmas and theorems above correspond directly to the seven statements in lean/YuleRecovery/Main.lean and the Palomar Challenge/Solution. The proof uses denominator clearing, composition, pointwise equality, the stated local linearity rule, and factoring. In Lean the integrals are abstract functionals, not a constructed stochastic process or measure theory; the application to Yule, the initial and newborn cohort integrals, probability coefficient extraction, and iteration are justified in the manuscript. The normalized algebraic identity is total in Lean even at a zero denominator; the probabilistic interpretation explicitly requires positive mass. All seven library theorems and their seven Solution counterparts passed the local axiom audit. The exact rational checker reproduced 576 kernel and 96 mixture cases. The independent Challenge contains seven intentional target holes. Comparator and NanoDa validation are pending.
