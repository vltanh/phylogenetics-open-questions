# Research record and remaining directions

## Selection

Catalogue question `lafond2019.2` asks whether ASTRAL's factor-two minimization guarantee is tight. Its source is the 2019 journal paper, with the question already present in the 2017 conference/preprint line. The repository catalogue marked this item open, with no recorded resolution. Repository directories and pull-request history were checked before choosing it; previously attempted quartet questions were excluded from this research batch.

The attractive target was a complete answer to the approximation question, rather than another proof of the known factor-two medoid argument. A lower bound must survive arbitrary recombination of allowed input splits. This became the main obstruction to address.

## What was established

The manuscript gives the sharp finite-profile ratio `2−2/k`, explicit optimum formulas for every `k≥3,H≥0,M≥1`, and unique optimum topologies for `k≥4`. The lower bound is uniform over all feasible binary candidates. The proof starts from the absence of one central split and the maximality of a binary hierarchy, classifies every available crossing split, and charges its unavoidable minority quartet resolutions.

The construction began with no stationary taxa (`H=0`). That family already approaches two as the number of inputs grows, but it does not reach the exact upper bound for each fixed `k`. Adding stationary taxa and taking `H=M=t` closes that gap. This is why the final paper includes all three parameters.

Independent review strengthened the original finite estimate from `2k/t` to `(k−1)²/(kt)`. It holds for every `t≥1` and gives explicit polynomial-size profiles with ratio greater than `2−3/k`.

## Representation work completed for the draft

The proof source develops binary hierarchies and laminar maximality, literal ordered caterpillars, pruning and suppression, injective relabeling, all bounded four-taxon restriction diagrams, arbitrary-size support counts, actual source trees, and the forced minority states. Thus the arithmetic theorem is connected to the claimed phylogenetic construction. Exact graph checks independently use shortest-path distances and edge cuts.

The package records source review rather than a Lean kernel result. No compilation or Palomar verification was requested or performed.

## What remains open

- Determine approximation guarantees for specified augmented split-selection rules. The present obstruction disappears if the missing central split is added; merely saying that an implementation adds some splits does not specify a mathematical algorithm to analyze.
- Optimize the number of taxa needed to approach the extremal ratio, or characterize all profiles attaining a given distance from the supremum.
- Classify the equality and tie structure at `k=3`. The optimal values are determined here, but uniqueness is asserted only from `k=4` onward.
- Study stability under perturbing quartet weights or imposing a stochastic model. The present result is deterministic unweighted quartet distance summed over input trees.

These are further directions, not conditions left unproved in the sharp-ratio argument. No new dynamic program or general statistical lower bound is claimed.
