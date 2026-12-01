# Research status and parked directions

## Eligibility and source audit

The round-2 catalogue row for `allman2011-clades.1` was open and unclaimed. Question `.4` is owned by another active PR, and `.8` was the subject of our previous PR; neither is included here.

The exact source is Allman–Degnan–Rhodes (2011), *Determining species tree topologies from clade probabilities under the coalescent*, JTB 289, 96–106, DOI 10.1016/j.jtbi.2011.08.006, Introduction page 97. The authors point to exchangeability-preserving multiple-merger variants, specifically Lambda coalescents.

The 2013 STAR paper, DOI 10.1089/cmb.2012.0101, already supplies the shared-clade statistic and Kingman consistency. Its Theorem 3.2 proof conditions on whether the resolved pair coalesces below the triple MRCA. We use that idea, not a claim that this earlier Kingman theorem is new. The new formal model explicitly supports nonbinary mergers and later arrivals of blocks with unequal descendant sizes.

Primary-source searches checked the 2011 and 2013 papers, Pitman's foundational rate convention, Eldon–Degnan (2012) on two-species multiple-merger genealogies, and Hybrid-Lambda (2015). Searches for combinations of “STAR”, “clade probabilities”, “multiple merger”, “Lambda”, “exchangeability”, and “identifiability” did not locate an explicit arbitrary-taxon Lambda STAR theorem. This search is evidence of a useful gap, not a proof of priority.

## Established here

1. Legal partition-merger histories produce laminar clades, with one distinct clade per nonempty merger event.
2. Their path law is permutation-equivariant when the per-subset weight depends only on the active count and arity.
3. Activating later dormant tokens commutes with permutations of initially active tagged tokens.
4. Expansion into unequal-sized disjoint leaf blocks preserves the actual tagged-clade count; earlier clades contribute zero for tags in different blocks.
5. A true resolved-clade witness gives a deterministic unit advantage, and a finite cut mixture gives a score gap at least its resolved mass.
6. Clade marginals determine the score matrix.
7. Actual merger subsets containing two fixed tags have total Lambda kernel rate equal to the mass functional, independent of the number of other blocks.

All numbered manuscript results have matching Lean proofs. Exact four-taxon probability enumeration is supplementary evidence for the model bridge.

## Remaining continuous-time obligation

A finite-sample Lambda coalescent has at most `n−1` nonempty merger events. Conditional on an arity word, branch interval, and arrivals from external populations, the choices of subsets are uniform. Integrating the holding times gives finite mixture coefficients depending on block counts and arities, not lineage labels. This is the route from the continuous-time MSC to the cut model, but a full Lean construction and disintegration theorem is not part of this package.

The polynomial kernel identity suggests the exact tagged-pair survival factor `exp(−Λ([0,1])t)`, and hence the gap lower bound `1−exp(−Σₑ Λₑ([0,1])ℓₑ)` on the shared path. The stochastic survival argument is also not formally completed here. Do not replace the open catalogue status with “solved” on the strength of the finite theorem alone.

## Parked generalized-STAR observation

The 2013 theorem allows a nonincreasing node-numbering sequence with a positive decrement somewhere. This full statement cannot extend unchanged to pure-star Lambda. On the balanced four-taxon species tree with Lambda equal to a point mass at 1, every possible proper gene clade is a depth-one cherry. If the first decrement is zero and only a deeper decrement is positive, all pair distances remain equal, although species branches are positive. Standard STAR has every decrement positive and is unaffected.

This observation is not included among the Lean-certified manuscript results. A useful next theorem would characterize numbering sequences that are universally consistent across all Lambda kernels. A positive first decrement is necessary by this example; a positive-probability root-child event suggests sufficiency. The branch-specific case requires care, and should not be claimed without a complete proof and formal counterpart.
