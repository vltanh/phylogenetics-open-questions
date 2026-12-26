# Verification and claim boundary

## Mathematical/source review

The main invariance calculation is an integral over full branch charts. Each named topology occurs in exactly `|Aut_colour(C)|` colour-labelling assignments, and transports differing by a topological automorphism have the same pushforward measure. They need not agree pointwise. Multiplying the full chart by `m(C)` and averaging over all assignments therefore restores one copy of each named topology. This handles tied lengths, continuous lengths and clock-induced ties without substituting metric stabilizers.

The executable raw-NNI sampler refreshes the new branch vector independently. It thus uses exactly `q(C,b;D,b') = k(C,D) h_D(b') / [2(n−2)]`. The NNI edge-count identity cancels the orbit-size ratio. It is not a length-preserving proposal with unaccounted Jacobians or canonicalization multiplicities.

For the deletion family, `n=m+2`, `E=2m+1`, `m>=2`. Rooting at anchor `10` leaves a rooted tree on the duplicate labels and anchor `01`. Deleting and re-inserting the second anchor gives `2m−1` positions per base tree; only the stem position makes the duplicates a clade. Two-site CFN likelihoods share each branch length. The ordinary exponential-prior argument therefore uses the second moment `v`, not the square of `u`.

## Lean scope

All theorem source proofs have been reviewed against the paper by the authoring agent and independently by the coordinating root agent. The independent review found no central mathematical issue within the declared formalization boundary. The library explicitly proves:

- a continuous measure lift from equal-sized finite labelling fibres;
- orbit-stabilizer and weighted raw-move reciprocity;
- accepted-flow MH balance and the cancellation formula;
- finite colour-profile subset counts and the clade probability coefficient;
- universal CFN spin-product bounds and their continuous evidence transfer;
- the arbitrary-size insertion-coordinate posterior and total-variation event inequalities;
- the exact exponential moment budget and shared-length two-site polynomial bound.

Concrete phylogenetic graph bridges are supplied as mathematics in the paper and exercised by independent code, rather than represented by a concrete Lean tree library: signature completeness/automorphism recurrence, tree-chart transport invariance, the NNI move graph, and the prune/insert bijection. The incidence substitution into the universal spin table is also a prose bridge. The exponential Laplace integral and independent-edge integration are standard probability inputs to the formal rational moment representation. These boundaries are deliberately exposed; no statement claims that an abstract cardinality or likelihood hypothesis alone formally certifies an arbitrary external phylogenetic software implementation.

## Execution evidence

`checks/results.json` records exact rational and exhaustive Python checks. `checks/package.py --check` checks all target signatures, definition replay, the official metadata schema, dependency pins, admission absence, PDF presence and deterministic archive hashes.

**Not run:** Lean elaboration, compilation, kernel checking, runtime axiom audit, Comparator, NanoDa, or external Palomar submission. “Source-reviewed” does not imply compilation success. The Solution contains source proofs; the Challenge alone has intentional target holes.

The manuscript is rendered and every page visually checked separately. Mathematical and publication-priority review by a person remains pending.
