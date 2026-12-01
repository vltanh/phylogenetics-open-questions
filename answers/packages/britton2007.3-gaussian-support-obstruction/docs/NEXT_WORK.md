# Britton2007.3 reassessment — not a claimed extension

This continuation adds a restart record only. The paper and its theorem claims are unchanged; the PR remains Partial.

## Direct geometric obstruction (classical background)

The source proposes pairwise distances as continuous common coordinates. For four leaves set A=d12+d34, B=d13+d24, C=d14+d23. Every additive tree metric belongs to the union of the three hyperplanes A=B, A=C, B=C. Thus every probability distribution supported on tree metrics is singular with respect to every nondegenerate Gaussian on R^6. Their total variation distance is exactly 1 at every sequence length. At a positive-pendant star, intrinsic tree space is locally R^4 times a tripod, not a 5-dimensional manifold. These are consequences of classical four-point/BHV geometry, not new findings. They refute a literal ambient-density interpretation but do not rule out weak approximation, topology-specific normal approximations, or restricted asymptotic claims at resolved trees.

Primary sources read:

- Britton et al. 2007, section 5.1, https://staff.math.su.se/tom.britton/papers/dqm008v1.pdf . The paper explicitly acknowledges infeasible distance vectors, then assumes a normal density and integrates over topology regions.
- Billera, Holmes and Vogtmann 2001, https://pi.math.cornell.edu/~billera/papers/treespace.pdf . This constructs the glued orthants and explicitly observes the nonmanifold structure.

## Concrete iid asymptotic candidate with unknown pendants

This is a candidate corollary of existing boundary-Laplace theory. The actual iid limit bridge is not formalized and the candidate is not added to the paper.

Generate iid CFN sites on a star with pendant fidelities (9/10,9/10,3/10,3/10). Fit all three resolved quartet models, with all five edge parameters free, equal topology priors and identical independent uniform fidelity priors (equivalently exponential branch lengths). The star lies at internal fidelity x=1. Its terminal edges are strictly positive and all16 pattern probabilities are positive.

For y in {-1,1}^4, the star probability is

    p(y) = [1 + sum_{i<j} a_i a_j y_i y_j + (prod_i a_i)(prod_i y_i)] /16.

The four nuisance derivatives are derivatives with respect to a_i. The internal-fidelity derivative for split L|R is sum_{i in L,j in R} a_i a_j y_i y_j /16. Form the Fisher matrix J by summing d(y)d(y)^T/p(y) for these seven derivative columns. Let A be its four-by-four nuisance block and S=C-B^T A^{-1}B its three-by-three Schur complement.

The exact arithmetic output is in ../checks/star_boundary_exploration.json. All leading principal minors of A and S are positive. In particular:

    S00 = 517767876/13502193031
    S11 = S22 = 1637210265372/3335041678657
    det(S) = 162679413013056/40364009436785671 > 0
    S11/S00 = 561457567/43857567, between 9 and16.

Changing to the positive internal-branch direction negates each internal score; changing the scale multiplies all three alike. The covariance remains positive definite and the relative volume factors are unchanged.

After nuisance elimination, write standardized scores z_j. The proposed iid limit, justified by boundary-Laplace and joint score CLT, has weights

    P_j = exp(max(z_j,0)^2/2)
    M_j = c_j exp(z_j^2/2) Phi(z_j), c_j proportional to 1/sqrt(Sjj).

Here r=c0/c1=c0/c2 lies strictly between3 and4. At z=(1,2,1), topology1 uniquely wins both:

- Profile weight ratio P1/P0=exp(3/2)>4>r.
- Phi(2)>Phi(1), so M1>M0 and M1>M2.
- Profile support exceeds posterior support because (r+1)Phi(1)>2>2Phi(2). Only Phi(1)>1/2 and Phi(2)<1 are used.

Numerically the two supports at this limiting score point are .6914384540 and .5320774046. The inequalities persist on an open neighborhood. A nondegenerate three-dimensional normal score law gives that neighborhood positive probability. Consequently, once the joint limit is rigorously supplied, there exists delta>0 such that

    liminf_n P(same unique maximizing topology AND profile support > posterior support) >= delta.

This is stronger than the finite known-pendant witness: actual iid data, unknown pendants, identical ordinary priors, and a nonvanishing large-sample failure probability. It is still a star-tree boundary result, so it does not settle a version restricted to fixed fully resolved generating trees.

## Prior theory and remaining proof burden

Susko2015, Bayesian Long Branch Attraction Bias and Corrections, DOI10.1093/sysbio/syu099, gives a boundary-Laplace expansion with topology-specific determinant factors and Gaussian orthant factors, extending Susko2008. Primary paper read: https://www.mathstat.dal.ca/~tsusko/doc/Syst-Biol-2014-Susko-sysbio-syu099.pdf . Its sections Setting and Assumptions and Laplace Approximations provide the relevant hypotheses and expansion. It cites a supplementary proof at DOI10.5061/dryad.g180s; the Dryad metadata was read, but the supplementary download returned403. No claim of reading that proof is made.

To turn the candidate into the requested matching Lean-paper result requires formalizing the multivariate score CLT, global localization/consistency of all three fits, boundary Laplace expansion with nuisance elimination, and the positive-probability open-event transfer. These are not supplied by the current Lean library. Treating them as assumed convergence hypotheses would leave the main phylogenetic question unresolved and would not meet the requested exact paper-proof match.

Recommendation for throughput: park the extension unless dedicating a separate substantial formal asymptotics effort. The geometric obstruction can be recorded as known background, and the candidate above is a precise restart point. Do not call the general catalogue question closed.
