# Selection and status

**Question:** `hendy2003.3`.

**Status: Claimed.** The exact requested integration is supplied as a certified branch-and-bound algorithm for homogeneous-clock CFN, with an additional JC implementation. It handles arbitrary finite taxon counts, prunes partial-topology completion classes, provides actual finite-positive incumbents, and terminates at every positive requested absolute or multiplicative likelihood tolerance.

The original Hendy–Holland discussion on p. ii72 proposes recursive cherry removal on larger clock trees and integration into a general likelihood branch-and-bound method. Its binary homogeneous-clock assumptions are preserved. The paper's separate nonclock question is outside this scope.

The original investigation screened the then-visible repository PRs. The integration review on 2026-12-01 rechecked the current catalogue and canonical packages: this is the only draft attached to this question, and no duplicate cherry completion-class clock-search answer was found. This audit establishes only repository nonduplication. The external literature screen found earlier rigorous interval likelihood optimization, so that ingredient is explicitly credited; no general claim of first discovery is made.

This question follows the completed scope assessment of `hendy2003.4`. Reusing its cherry bound makes a concrete algorithmic result feasible without changing that separate question's claims.

## What is settled

- A projected prefix bound applies uniformly to all full topology completions.
- Ranked increment charts cover the finite-positive clock model and its distributional closure without an imposed upper length cap.
- Exact rational midpoint models give positive feasible lower bounds.
- An explicit likelihood modulus supplies a finite dyadic depth and finite adaptive-state bound.
- The implementation returns a global absolute-gap or multiplicative-ratio certificate.
- A nontrivial exact example prunes 70 of 105 five-taxon topologies before expanding a full topology in the search.

## Separate limitations and future questions

The objective certificate does not select the exact ML topology at finite tolerance, prove a unique optimizer, or establish finite-length attainment. Worst-case work remains exponential. Broader substitution models, empirical scalability, sharper parameter bounds, nonclock inference and a formal operational semantics for the Python enumerator/queue remain separate work.

The finite Lean targets now pass pinned compilation, all 59 target axiom audits, both Comparator kernels and a complete 445-declaration axiom audit. The new unpublished answer remains Claimed. Specialist human review remains pending.
