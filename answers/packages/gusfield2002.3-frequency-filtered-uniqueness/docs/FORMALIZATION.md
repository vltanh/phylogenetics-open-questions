# Proof guide

[Paper](paper.pdf) · [Theorem map](theorem-map.tsv) · [Machine-readable targets](../checks/target-map.json) · [Verification](../SUBMISSION.md)

The [Challenge](../lean/palomar/FrequencyUniqueness/Challenge.lean) uses shared definitions from `Defs`, `SamplingDefs`, `EpochDefs` and `ClockDefs`. The [Solution](../lean/palomar/FrequencyUniqueness/Solution.lean) applies the proofs from the [library](../lean/FrequencyUniqueness.lean). All results use labelled copies and compare unordered pairs of complete rows independently within each person. The definitions `Compatible` and `RootCompatible` are the unrooted and known-zero matrix criteria. Their interpretation as tree criteria is given on paper.

## Filtered pairing

`Shores` proves that inclusion-minimal shores in a compatible complement-closed split system are disjoint. `Phase` proves the both-homozygotes criterion from genotype equality. `Matching` counts pair-avoiding injections by restricting permutations and comparing fibres. `Main` takes the union bound over minimal shores. `Envelope` and `Consequences` give the exponential estimate and its limit. `Rare` transfers the filtered bound to the known-ancestor model. The formal probability is the fraction of permutations in the event. The fact that every unordered matching has the same multiplicity is explained on paper.

## Fixed sites

`Boundary` and `Rare` move a private mutation and prove ambiguity using another heterozygous column. `Weights` and `Conditional` evaluate the probability of missing a clade class and use independent site blocks to bound rooted uniqueness for fixed lengths. `Kingman` integrates the result under `KingmanMarginals`. `Clocks` obtains those assumptions from measurable clade lengths, a sum over integrable holding times with given means and the exponential delay law for each pair. `Limit` proves the subexponential regime and the quadratic example.

The result `kingman_counterexample` quantifies over probability spaces satisfying `KingmanClocks`. The construction from independent exponential holding times and uniform merger choices, including the pair survival calculation, is on paper.

## Conditioned site count

`Clocks` integrates the exponential and Poisson densities and factors the likelihood. `EpochTrace` specifies the recurrence for singleton survival, uniform selection of that lineage, continued separation from its partner, and the final identification with a matrix event. The paper derives this trace given the allocation. `Clocks` and `Epoch` evaluate its products and sum disjoint witnesses. `Allocation` and `Conditioning` control the total count outside the oldest epoch and the probability of an eligible allocation. `Consequences` and `Clocks` give the asymptotic lower bound for ambiguity, including `poisson_counterexample` for the likelihood ratio.

The formalization takes the projected merger probabilities as inputs. It does not build the full random tree process. The resulting limit inferior bound for ambiguity permits a positive limiting probability of uniqueness under Poisson conditioning.

## Independent checks

[verify.py](../checks/verify.py) enumerates full resolutions, adding the all-zero sequence for the rooted criterion. [coalescent_checks.py](../checks/coalescent_checks.py) enumerates merger histories on small samples, places mutations on the resulting clades and computes the count law using exact rational arithmetic. These programs and the numerical examples are outside Lean.
