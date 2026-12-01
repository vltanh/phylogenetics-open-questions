# Branch lengths from gene-tree clade probabilities

Catalogue question: `allman2011-clades.4`, Allman, Degnan and Rhodes (2011),
DOI [10.1016/j.jtbi.2011.08.006](https://doi.org/10.1016/j.jtbi.2011.08.006).

**Status: open; no solution or verified MSC identifiability theorem is claimed here.**

The original paper conjectures that the internal coalescent branch lengths of
arbitrary species trees are identifiable from gene-tree clade probabilities.
The literature searches performed for this project did not locate a general
resolution. Recovering lengths from the full rooted or unrooted gene-tree
distribution is a different, already solved problem.

## Earlier routes checked

1. Full-tree clade probabilities cannot generally be marginalized to rooted
   triple probabilities for arbitrary gene-tree distributions. The uniform
   distributions on these two triples of rooted four-taxon trees have identical
   probabilities for every full-tree clade:

   - `(a,((b,d),c))`, `((a,(b,c)),d)`, `(((a,b),d),c)`;
   - `(a,((b,c),d))`, `(((a,b),c),d)`, `((a,(b,d)),c)`.

   The restricted-triple probability of `ab|c` is respectively 1/3 and 2/3.
   This is not an MSC counterexample; it rules out a universal marginalization
   shortcut.

2. Clade marginals determine expected gene-tree internode distances and expected
   common-ancestor topological depths by linear sums. Their MSC values depend on
   lineage-count distributions in several species subtrees. No triangular
   inverse to coalescent lengths was established.

3. Exploratory exact two-color Kingman calculations rule out a naive affine
   recovery scheme already for the five-taxon shape `(((a,b),(c,d)),e)`.
   On a six-taxon caterpillar only the bottom cherry edge exponential is
   individually affine in the full clade-probability vector. These calculations
   are exploratory, not a formal impossibility theorem for nonlinear recovery.

The initial exploration pivoted to the separately completed six-taxon split-root
problem in `allman2018-splits.3-six-taxon-root`. That package is unchanged by
this continuation.

## Continuation: a uniform candidate for arbitrary binary topologies

The following is a proof plan, not a completed formal result. It concerns every
fixed rooted binary species-tree topology with one sampled lineage per taxon.
There are m = n - 2 internal edges. Write x_e = exp(-t_e), and let P_e(x) be
the probability of the true species clade below edge e.

The intended first theorem is

    P(0) = 1,       DP(0) = -(2/3) I.

Polynomiality of the actual MSC in the variables x_e is already formalized in
the dependencies identified below. The new obligation is the model-level
boundary calculation, not the inverse-function theorem.

### Actual-model sorting-axis bridge

Fix a non-root edge e and its finite length t > 0. Put every other species
edge at length u, and let u tend to infinity. Use the literal MSC forest
recursion, replacing the population kernel at e by Kingman's finite-time
transition and all other population kernels by Kingman's absorption kernel.

The intended proof has four steps.

1. **Convergence of the actual MSC.** Induct over species clusters in the
   existing forest recursion. Finite sums and products commute with limits.
   On a valid entering forest, the existing theorem
   `tendsto_kingmanTransition` gives convergence to absorption.
   If an entering forest is invalid, at least one child-forest probability
   vanishes identically by the existing support theorem; its entire summand is
   zero. This avoids asserting convergence on arbitrary invalid forest states.

2. **Support at the boundary.** Every supported limiting forest contains every
   species clade below it except possibly e. At any absorbed node A, the
   outgoing forest has one root covering A, hence contains A. Earlier clades
   persist because mergers only add clusters. This is a structural induction
   using the actual Kingman kernels, not an assumed identifiability property.

3. **A local laminarity argument.** Let A and B be the two children of the
   target clade C, let S be its sibling, and let Q = C union S be its parent.
   Choose a in A, b in B, c in S. In any gene-tree hierarchy containing
   A, B, S, Q, the event that a clade contains a and b but not c is equivalent
   to C being a clade. Indeed, laminarity forces such a clade D to contain
   A union B, lie inside Q, and be disjoint from S; therefore D = C.
   All four neighboring clades are present in the limiting model. Singleton
   children and the root are included as trivial clades.

4. **Use the established rooted-triple formula.** The chosen triple isolates
   edge e: its internal species-tree length is exactly t. Its probability is
   1 - (2/3) exp(-t) for every finite u, by the already formalized marginal
   consistency and three-lineage formula. Taking the genuine MSC limit yields

       P_e(z e_e) = 1 - (2/3) z,
       P_d(z e_e) = 1  for d != e,      0 < z < 1.

   Polynomial continuity and uniqueness then give the derivative at zero.

This route avoids reconstructing a full three-alternative NNI distribution.
It also avoids treating clade marginals as if they were marginal triple data.

### Intended generic-local consequence

The Jacobian determinant of P is a polynomial whose value at zero is
(-2/3)^m. It is therefore not the zero polynomial. Outside its proper
algebraic zero set, the inverse-function theorem would give local
identifiability of all internal lengths on the fixed topology.

This is not a global injectivity argument by itself. Disconnected, finite
ambiguities away from the singular set would still require exclusion.

### Intended explicit global region and recovery algorithm

Once the axis identity is proved, write

    P_i(x) = 1 - (2/3) x_i + R_i(x),

where every monomial of R_i has total degree at least two. Define the computable
rational constants

    K = max_i sum_alpha |coefficient(R_i, alpha)| * |alpha|,
    B = 1 + K,
    epsilon = 1 / (3 B).

On the cube [0, epsilon]^m, a telescoping monomial bound gives

    ||R(x) - R(y)||_infinity <= K epsilon ||x-y||_infinity,
    ||P(x) - P(y)||_infinity >= (1/3) ||x-y||_infinity.

Thus the cube would be globally injective, with inverse Lipschitz constant at
most 3. For data q in the model image, the projected iteration

    x_next = projection_[0,epsilon]^m ((3/2) * (1 - q + R(x)))

would contract by at most 1/2 and converge from any point of the cube.
Projection also gives a unique fixed point for arbitrary noisy data; the
distance to a true parameter in the cube would be at most three times the
coordinatewise data error. This is a uniform algorithm once the exact
coalescent polynomials are supplied. No polynomial-time or practical
large-n complexity claim has been established.

There is a stronger global data certificate. For every positive parameter
vector, without a high-sorting assumption, the true-clade event is contained
in its isolating-triple event. Therefore

    P_e(x) <= 1 - (2/3) x_e.

Consequently, if observed exact clade probabilities satisfy

    1 - q_e <= 2 epsilon / 3  for every true internal clade e,

then **every positive-length competitor on that same topology** has
x'_e <= epsilon. Injectivity on the cube would exclude all such competitors,
including those not initially assumed to lie in the cube.

A sufficient nonempty parameter region is [0, epsilon/2]^m: the coefficient
bound gives

    1 - P_i(x) <= epsilon/3 + K epsilon^2/8
                <= 3 epsilon/8 < 2 epsilon/3.

Thus the proposed theorem would be a global identifiability result on an
explicit region for every binary topology, not merely a local inverse.
The topology is fixed in this proposed statement. Combining it with a
separate topology-recovery theorem would require explicitly stating that
additional theorem and its hypotheses.

## Dependency and formalization checkpoint

The planned reuse is of actual finite-forest Kingman/MSC developments:

- `vltanh/lean4-adr11`, commit
  `c92685a0218c0404829f574e88a4768446bfc6de`.
- Its declared `formal-phylogenetics/lean4-phylogenetics` dependency, commit
  `3fcabfd7d191990dda268b0b3968d945b65eb59a`.
- Lean `v4.37.0-rc1`; mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The local phylogenetics inspection initially used newer commit
`9e0f6494e289ceb1844356bd972255be53331209`; `MSC.Basic` was subsequently
retrieved at the proposed pinned dependency and its required APIs match.
The dependency closure was not built in this continuation.

Principal modules and lemmas:

- `Phylogenetics.MSC.Defs`: `forestDist`, `populationKernel`.
- `Phylogenetics.MSC.Basic`: `forestDist_support`,
  `forestDist_sum`, `populationKernel_support`,
  `IsHierarchy.isForest_entering`.
- `Phylogenetics.Coalescent.Absorption`:
  `tendsto_kingmanTransition`, `kingmanAbsorption_apply`,
  `kingmanAbsorption_sum`.
- `Phylogenetics.Coalescent.Forest` and `Factorization`:
  `jumpMatrix_pow_support`, `kingmanTransition_support`,
  `lineages_mem_of_card_roots_eq_one`.
- `Phylogenetics.Hierarchy.Basic`:
  `IsHierarchy.exists_mem_childClusters_superset`,
  `IsHierarchy.childClusters_eq_pair`, parent-cluster lemmas.
- `Phylogenetics.MSC.History`: `model_section3_polynomial`.
- `Allman2011.Introduction.Proposition1`:
  `triple_rootedTripleProb_of_resolved`, `triple_exists_witness`,
  and proved rooted-triple marginal consistency.

The two principal imports have a closure of 27 non-mathlib source modules
in the inspected checkouts. No assumptions of invertibility, recovery, or
the desired sorting-axis identity are intended.

`research/Boundary.lean` contains the one-edge finite forest recursion and its
support theorem. It compiled with Lean `v4.37.0-rc1` in the
`formal-phylogenetics/lean4-phylogenetics` checkout at
`9e0f6494e289ceb1844356bd972255be53331209`. The axiom audit for
`CladeLengths.axisForestDist_support` found only `propext`, `Classical.choice`
and `Quot.sound`. Run `lake env lean` on this file from that dependency
checkout after building `Phylogenetics.MSC.History`.

### Explicit remaining obligations

- Prove the actual-MSC-to-absorbed-recursion limit and normalization.
- Construct the neighboring-clade frame for every internal binary edge and
  prove the laminar event equivalence.
- Connect the boundary law to the chosen rational polynomial representatives;
  establish the axis identities and Jacobian formula without hypotheses
  encoding those identities.
- Formalize the generic-local conclusion, coefficient bounds, projected
  contraction, and global data certificate.
- Keep model scope precise. One lineage per taxon is the present target.
  Existing `MSC.MultiSample` extension lemmas suggest a later corollary for
  one or two sampled lineages per species. Three or more samples introduce
  unresolved sampling nodes and need a different boundary calculation.
- Recheck novelty before making publication claims.

The general global conjecture outside the certified long-branch region would
remain open even if all of the proposed work above were completed.
