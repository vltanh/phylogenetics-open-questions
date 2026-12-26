# Proof map

The [paper](paper.pdf) uses two graph laws. The held-out block model
isolates the effect of abstention. The chain calculation evaluates
weight selection and clustering on the very same bridges.

## Population calibration

[Basic](../lean/VoteWeights/Basic.lean) and
[Calibration](../lean/VoteWeights/Calibration.lean) treat Theorem 1
and Proposition 2. Conditional vote masses form a product.
On a supported pattern both class likelihoods are positive for
interior accuracy at positive coverage. The odds, logistic posterior
and conditional risk comparisons allow full coverage and voters
that never vote. On an all-abstain pattern the posterior is the
prior when defined. CVC masks this pattern separately.

The first absolute moment determines coverage. Pair products and
an oriented anchor give the signed strengths. At balance a voter
pair can have identical observed laws with different posterior odds.
The sampling bound from Hoeffding's inequality and the example with
dependent copies of a voter are arguments in Section 2.

## Held-out recovery

[MaskRule](../lean/VoteWeights/MaskRule.lean) derives the permitted
pairs in Theorem 3 for a merging voter and a fragmenting voter.
The blocks have matching finite group sizes. The graph mass uses one
ordered representative of each unordered edge. The probability
interpretation holds for all sufficiently large block sizes.

[Degree](../lean/VoteWeights/Degree.lean) proves the sharp binomial
tail order and the critical rate equation. The equality case uses
the inverse square root of the logarithm. [Failure](../lean/VoteWeights/Failure.lean)
uses the common-edge bound from [Bernoulli](../lean/VoteWeights/Bernoulli.lean).
[Singleton](../lean/VoteWeights/Singleton.lean) and
[Multiple](../lean/VoteWeights/Multiple.lean) control the internal
cuts. [CrossLimit](../lean/VoteWeights/CrossLimit.lean) uses
characteristic functions to treat the cross count, including the
Gaussian boundary.

[Phase](../lean/VoteWeights/Phase.lean) proves `cvc_wcc_phase` for
existence of a legal recovering run and `selected_wcc_phase` for
any fixed choice of legal output. These probabilities may differ at
finite size. The numerical illustration and coupling to the unmasked
graph are manuscript applications.

## Reusing the graph for weight selection

[Chain](../lean/VoteWeights/Chain.lean) constructs voter partitions
with singleton ports when each clique has at least two core vertices.
The identity `chain_voted_graph` reduces voting on these partitions
to voting on bridges. The initial full voter has positive weight
in every rule used here. Equality of component relations is equivalent
to equality of bridge decisions.

[BridgeVote](../lean/VoteWeights/BridgeVote.lean) gives the finite
law in Theorem 4. [Recovery](../lean/VoteWeights/Recovery.lean)
proves that the choice depends only on votes and computes majority
recovery. [SelectionWalk](../lean/VoteWeights/SelectionWalk.lean)
proves the change of sign at five bridges by the weighted walk and
finite recursion. [Selection](../lean/VoteWeights/Selection.lean)
bounds failure by tilting the restricted product law.
[Marginal](../lean/VoteWeights/Marginal.lean) proves the bridge
accuracy bound, the vanishing recovery limit and the ratio limit.

## Reproduction

[verify.py](../checks/verify.py) checks moments and cut counts.
[chain.py](../checks/chain.py) reconstructs clusterings and their
weighted graphs and computes recovery by an exact convolution.
These finite examples complement the general proofs.

[Challenge](../lean/palomar/VoteWeights/Challenge.lean) specifies the
targets. [Solution](../lean/palomar/VoteWeights/Solution.lean) applies
the library theorems. The [audit](../lean/scripts/Audit.lean)
checks transitive axiom use independently of the challenge stubs.
The [comparison script](../checks/comparator.py) exports both modules
from a local build and invokes Comparator with Lean, NanoDa and
verified con-ron.
