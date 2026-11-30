# An alphabet-free, uniform-time Fitch guarantee on Yule trees

**Catalogue question:** `gascuel2010.2` (Partial).  **Claimed result:** a sufficient all-height root reconstruction theorem for finite alphabets and arbitrary conservative or nonconservative continuous-time rate matrices.  **Verification:** exact combinatorial tests and mathematical proof draft and independent finite checks; Lean is an uncompiled draft.

## Abstract

Gascuel and Steel (2010) determined a sharp Yule-tree reconstruction phase transition for two-state maximum parsimony and asked for results with more states. We give a simple quantitative sufficient condition independent of alphabet size. Let a pure-birth Yule tree grow from a single ancestor for arbitrary time `t>=0` at speciation rate `lambda>0`. A finite-state continuous-time Markov chain with a state-independent upper bound `mu` on its total instantaneous *exit rate* evolves along each lineage; children independently inherit the parental state at a split. No symmetry, stationarity, reversibility, or conditioning on the realized number of leaves is assumed. If `mu/lambda<=1/36`, the ordinary Fitch estimate contains the true root state as a *unique singleton* with probability at least

`1-(1-sqrt(1-36 mu/lambda))/6 >= 5/6`

at every time. The first expression equals `1-3mu/lambda+O((mu/lambda)^2)` at small rate ratios. The argument uses two subset-failure events, the branching-process Kolmogorov equations, and a sharp two-variable rectangular supersolution. This is a uniform-time sufficient guarantee, not a sharp phase transition or a converse. Existing binary and fixed-time asymptotic theorems are credited.

## 1. Model and source problem

Let `A` be any finite state set with `|A|>=2`, and fix initial root state `s`. The evolving character follows a continuous-time generator `Q`: `Q_ij>=0` for `i!=j` and `Q_ii=-sum_(j!=i) Q_ij`. Put `mu=max_i(-Q_ii)`. The Yule process has speciation rate `lambda`; a lineage that speciates has two children bearing its current character, each evolving independently. At the terminal time t, Fitch's algorithm computes a nonempty subset `F_t` of A from the character states at all extant leaves. For two Fitch sets U,V, their combination is `U cap V` if the intersection is nonempty, and `U cup V` otherwise. Define probabilities, conditional on root state s,

`x_s(t) = Pr[s notin F_t]`,  `y_s(t)=Pr[F_t != {s}]`.

Both start at zero. The probability of unambiguous correct reconstruction is `1-y_s(t)`; ordinary Fitch tie-breaking accuracy is at least that. For a general generator we do **not** identify x or y with a single scalar insensitive to the initial state. The comparison uses only `mu`, so it works simultaneously for every s.

The 2010 Gascuel-Steel Theorem 2.3 solves the symmetric *binary* case exactly; `gascuel2010.2` asks for extensions to larger state spaces. Heyang Li (2011, Section 5.2) already derives multistate Yule Fitch differential recurrences in the symmetric model. Thus the multistate ODE framework itself is **prior work**; the claim here is the two-event scalar comparison and its finite-rate, all-time guarantee even for arbitrary nonsymmetric generators. The 2020 Gascuel-Steel paper proves fixed-height consistency as speciation rate tends to infinity under a positive rate matrix (including HKY), using a different limit. Neither the binary transition nor that fixed-height limiting statement is claimed new. A separate repository PR #271 bounds Fitch error uniformly over deterministic binary trees whose individual edge change probabilities are all small; a Yule tree may have long edges, and this theorem does not assume small individual edge probabilities. Prior publication priority for the present explicit bound requires specialist review.

## 2. Two universal subset-event inequalities

**Lemma 1.** Let `J(U,V)` be Fitch's combination of nonempty subsets U,V and let s be any state. For any independently sampled sets U,V,

`Pr[s notin J(U,V)] <= Pr[U!={s}] Pr[V!={s}]`,

`Pr[J(U,V)!={s}] <= Pr[s notin U] + Pr[s notin V] + Pr[U!={s}] Pr[V!={s}]`.

**Proof.** If either input is `{s}`, then the output contains s. Thus exclusion of s implies both inputs differ from `{s}`. If both inputs contain s and either is `{s}`, their nonempty intersection is `{s}` and is the output. Thus a non-singleton output can occur only when one input excludes s or both differ from `{s}`. Apply independence, a union bound, and the first observation. These are deterministic set implications, independent of the alphabet size and of the substitution model.

## 3. The Yule generator and scalar comparison

For every nonempty subset B and starting state i, let `f_i(B,t)=Pr[F_t=B | root=i]`. Standard first-event conditioning for a finite-state Markov branching process yields the polynomial ODE

`f_i'(B,t) = sum_j Q_ij f_j(B,t) + lambda ( sum_(U,V:J(U,V)=B) f_i(U,t) f_i(V,t) - f_i(B,t) ).`        (1)

Initial values are `f_i({i},0)=1`, zero elsewhere. This equation can also be justified by a dt expansion: with probability `lambda dt+o(dt)` the root lineage splits immediately, with probability `Q_ij dt+o(dt)` it first changes to j, and otherwise no event occurs. The full state system has finitely many components and a polynomial right-hand side, so solutions are continuously differentiable on finite intervals.

**Lemma 2.** For every starting state s and t>=0,

`x_s' <= mu + lambda (y_s^2 - x_s)`,

`y_s' <= mu + lambda (2 x_s + y_s^2 - y_s)`.                 (2)

**Proof.** For an event E on the output set, the mutation component is `sum_(j!=s) Q_sj [Pr(E|root=j)-Pr(E|root=s)] <= sum_(j!=s) Q_sj <= mu`. This holds for either event without requiring symmetry. At a Yule split the two child trees are iid conditional on state s. Lemma 1 gives split-event bounds `x_split<=y_s^2` and `y_split<=2x_s+y_s^2`. Subtract the unsplit probabilities in (1).

## 4. Explicit all-time reconstruction theorem

Put `rho=mu/lambda` and assume `0<=rho<=1/36`. Set

`b(rho) = (1 - sqrt(1-36 rho))/6`,       `a(rho)=b(rho)/3`.

Then `0<=b<=1/6`, `rho=b/3-b^2`, and

`rho+b^2-a=0`,  `rho+2a+b^2-b=0`.                      (3)

**Theorem 3 (alphabet-free all-time bound).** Under the above model, for every initial state s and every t>=0,

`0<=x_s(t)<=b(rho)/3`, `0<=y_s(t)<=b(rho)`.

Consequently,

`Pr[F_t={s}|root=s] >= 1-b(rho) >=5/6`,

and ordinary Fitch uniform tie-breaking reconstructs the root with probability at least `1-b(rho)`. This holds **simultaneously for every finite alphabet size, every generator with maximum exit rate <=mu, and every elapsed time**, with no upper bound on the longest random edge of the Yule tree.

**Proof.** Write comparison vector field

`G(u,v)=(mu+lambda(v^2-u), mu+lambda(2u+v^2-v))`.

It is quasimonotone increasing: its first component is nondecreasing in v for v>=0, and its second in u. Lemma 2 means `(x_s,y_s)` is a coordinatewise differential subsolution. The constant pair `(a,b)` is a supersolution by (3), and initial `(x_s(0),y_s(0))=(0,0)<=(a,b)`. The standard cooperative-system comparison principle (equivalently, comparison with the constant invariant rectangle by a first-exit/Gronwall argument) gives `(x_s(t),y_s(t))<=(a,b)` for all t. The lower bounds are probabilities. Taking complements proves the claim. Equality `rho=1/36` is allowed because the vector field is tangent to the upper boundaries.

**Proposition 4 (optimality within these simple rectangular certificates).** Suppose constants a,b>=0 satisfy `a>=rho+b^2` and `b>=rho+2a+b^2`. Then `rho<=1/36`. Conversely for each `0<=rho<=1/36`, the above choices meet the inequalities with equality.

**Proof.** Eliminating a gives in direct probability coordinates `(a,b)`, elimination gives `b>=3rho+3b^2`, or `rho<=b/3-b^2`. The parabola `b/3-b^2` has maximum `1/36` at `b=1/6`. The given values solve the boundary equations. Thus 36 is the best threshold *for this two-event constant-rectangle argument*, not the sharp Fitch reconstruction threshold.

## 5. Interpretation and limitations

- The bound uses `mu` as **total state exit rate**. In an r-state symmetric model with off-diagonal rate c, `mu=(r-1)c`; our condition reads `lambda>=36(r-1)c`. If the model parameter convention already denotes total exit rate, the factor `(r-1)` is absent.
- Ordinary Fitch tie-breaking is at least as accurate as the uniquely correct event, but no tight root accuracy, converse threshold, monotonicity in t, or critical-state asymptotic is asserted.
- Nonreversible, nonstationary rate matrices are covered because mutation only enters through a total-exit bound. A clock along each lineage arises from the Yule time construction, but branch lengths are random and unbounded; we do not impose an equal-edge or deterministic molecular clock.
- The probabilities are averaged over the unconditioned Yule random tree at fixed elapsed time. **No assertion is made conditional on the realized number of leaves or on any fixed tree topology.** The theorem concerns a single homologous character and known extant tree topology for the decoder. It does not claim inference of topology, ancestral event counts, or finite-sample guarantees from sequences.
- The full branching-process law and cooperative comparison theorem are classical analytic inputs. The bundled Lean drafts match the finite set inequalities and the polynomial barrier; a full construction of the Yule probability law and its differentiability is not yet kernel formalized.

## 6. Independent checks and reproduction

`python3 checks/verify.py` exhaustively checks both set-event implications for r=2,...,6 and every root state, then verifies rational barrier identities and numerical trajectories from the full subset-probability ODE for r=2,3,4 and a nonsymmetric three-state generator. The ODE integration is a sanity check, not a proof. The paper's actual theorem uses (1)-(3) and comparison; no numerical assumption is made.

## References

Gascuel & Steel (2010), *Inferring ancestral sequences in taxon-rich phylogenies*, Math. Biosci. 227:125-135, doi:10.1016/j.mbs.2010.07.002.

Gascuel & Steel (2020), *A Darwinian Uncertainty Principle*, Syst. Biol. 69:521-529, doi:10.1093/sysbio/syz054. Their Theorem 2 is fixed-height large-speciation-rate consistency with general positive rate matrices, not the present uniform-time finite-rate bound.

Li (2011), *Ancestral Reconstruction: Comparing Majority Rule with Parsimony*, University of Canterbury report, https://www.canterbury.ac.nz/content/dam/uoc-main-site/documents/pdfs/d-other/Ancestral%20state%20reconstruction.pdf; Section 2 establishes binary Yule monotonicity (`gascuel2010.1`) and Section 5.2 derives symmetric multistate Yule Fitch differential equations. Both are credited prior results.

See the source/priority audit and the adjacent catalogue PR #271 for the deterministic short-edge result and its different hypotheses.
