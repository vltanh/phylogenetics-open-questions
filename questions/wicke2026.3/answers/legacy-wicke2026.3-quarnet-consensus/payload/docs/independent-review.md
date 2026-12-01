# Review: fixed-scaffold single-gall consensus reduction

Date: November 30, 2026. Independent mathematical and source review only.
No Lean compilation, kernel replay, Comparator, NanoDa, or external review was
performed. This reviewer did not author or edit the consensus implementation.

## Scope and files reviewed

Reviewed `GallConsensus/Defs.lean`, `Amplification.lean`, `Anchor.lean`,
`Decomposition.lean`, the port-normalization and charging definitions in
`Quarnets.lean`, and the corresponding restriction, unfolding, amplification,
and hardness arguments in `docs/paper.tex`. This is a targeted second review of
the exact reduction, not a duplicate complete implementation or literature audit.

The claim is NP-completeness of the constrained consensus problem over one
supplied gall scaffold, fixed pendant taxon groups/trees, and a distinguished
hybrid attachment. The paper correctly does not infer hardness of an
unrestricted network median merely from restricting its candidates.

## Findings

1. **Anchor repair.** Writing the ordinary port word as `L,O,R` and taking
   `R,reverse(L)` preserves every same-side representative quartet's opposite
   port. Every pair straddling O already disagrees with every endpoint-anchored
   input because the candidate's opposite port is O. Consequently any repaired
   pair loss is at most its old loss. The explicit rank formula places right-side
   variables in `[0,m-o-1]` and left-side variables in `[m-o,m-1]`, so the ranges
   are disjoint and the rank map is injective. The Lean pointwise statement
   includes the needed distinctness and bounds; it does not assume optimality or
   that the candidate anchor is already an endpoint.
2. **Exact multiplicities.** The varying labelled taxon-quartet classes are
   precisely H/O/two variables, H/three variables, O/three variables, and four
   variables. Their multiplicities are respectively `K^2`, `K`, `K`, and one per
   port tuple. `rawDistance` enumerates actual subsets of the three disjoint taxon
   blocks. `nonquartet_loss_zero`, the selected-cardinality sum identities, and
   `pairLossSet_sum` account for the otherwise extraneous subset choices and
   derive the coefficients in `rawDistance_eq_fullDistance`. There is no
   assumption that a weighted objective is already an unweighted taxon distance.
3. **Amplification.** With `a=2 M choose(m,3)`, `b=M choose(m,4)`, and `K=a+b+1`,
   the residual cap is `a K+b`, strictly below `K^2`. Since anchor scores are
   integers, the threshold `K^2 B+R` is equivalent to anchor score at most B for
   every candidate. The direction of both inequalities and the residual offset
   in the target threshold are correct.
4. **Decision equivalence.** An endpoint gall realizes any Kemeny ranking's
   anchor score exactly. Conversely an arbitrary threshold-feasible candidate
   is repaired to a ranking with no greater anchor score. Thus the quantified
   equivalence in `taxon_quartet_reduction` has the right witnesses on both sides.
   For four inputs K is polynomial in the ranking size, and the explicit network
   has `2K+m` taxa. The paper requires `m>=2`, ensuring a cycle of at least four
   ports; the finite arithmetic Lean statements valid at smaller m cause no
   invalid network instance in the complexity reduction.
5. **Pruning interpretation.** In the stated cyclic-port-word model, H plus
   three ordinary ports gives the cycle whose opposite port is the middle one;
   four ordinary ports give the first-two/last-two split. Repeated attachments
   leave at most three ports and a fixed pendant restriction. I found no
   mathematical counterexample in this family. The formal representation uses
   these explicit normal forms; it is not a formal implementation of an external
   general network-isomorphism or arbitrary graph-pruning library. The paper
   states this boundary clearly.

## Source status and remaining boundaries

No concrete mathematical or obvious source-level defect was found in the
reviewed reduction modules. The finite `decide +kernel` proof scripts remain
unexecuted drafts, as do the other Lean proofs. Published four-ranking Kemeny
hardness and the polynomial-time machine interpretation are cited external
background; the encoded new conclusion is the explicit finite instance
equivalence. This review did not audit the final generated Challenge/Solution
package or benchmark claims, and makes no kernel-verification claim.
