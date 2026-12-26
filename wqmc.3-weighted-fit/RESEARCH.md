# Established results and remaining work

## Completed in the paper and Lean source

The complete finite-coordinate results are: perfect fit exactly identifies strictly positive weighted profiles; a maximal positive one-parameter six-caterpillar family has identical profiles and nonproportional metrics; every positive balanced six-leaf tree is rigid; unequal-end-cherry and matched six-leaf caterpillars are rigid; every positive seven-leaf caterpillar is rigid; the stated raw local attachment observations uniquely determine their split and pendant lengths.

The six-fibre has unnormalized linear-system rank 7 at `(1,1,12,12,1,1,1,1,1)`. Its kernel contains that vector and `(-25,-25,15,33,29,29,0,2,4)`. This rank is independently checked exactly, but no paper theorem depends on an executable rank result. We have not classified every exceptional positive six-caterpillar configuration.

## Candidate extension to all positive binary trees

The natural next theorem is: for every positive binary metric tree on at least 7 leaves, its quartet topologies and normalized weights determine all edge lengths up to scale.

There is a plausible complete mathematical route:

1. In an ordinary binary unrooted tree, either the internal induced graph is a path, giving a caterpillar, or the tree has at least 3 cherries. In the latter case, choosing the two leaves of 3 cherries gives a balanced six-leaf restriction.
2. A caterpillar on at least 7 leaves has a seven-caterpillar restriction; the explicit theorem supplies a rigid metric core.
3. Once one rigid core is fixed up to scale, attach the other leaves one at a time. For an attachment inside a fixed internal edge, choose two leaves beyond each endpoint and use the two local formulas from Proposition 1. For an attachment inside a pendant edge, one replacement quartet determines the relevant path sum, and a quartet containing both old and new leaves recovers the split.
4. Quartet topology consistency identifies the attachment edge. The local formulas identify all lengths, so induction would give the full tree metric.

**This extension is not a theorem of the package.** The Lean library currently has the explicit finite tree coordinates and exact local attachment algebra. It does not yet provide a raw arbitrary-graph tree representation with all of the following bridges:

- extraction and suppression of an arbitrary leaf restriction, including invariance of induced quartet lengths;
- a formal proof of the alternative between at least three cherries and a caterpillar and the selected core's positive edge coordinates;
- existence of the required witness leaves and quartets for each attachment, including pendant-edge cases;
- an induction that lifts local recovered edge coordinates back to every edge of the original graph;
- a formal topology-reconstruction or attachment-edge identification theorem.

A theorem whose hypothesis merely supplies a “rigid chart cover” would not fill these gaps. The manuscript deliberately makes no such substitution.

## Why work stopped at the bounded characterization

The six-fibre and complete seven-caterpillar theorem give a sharp useful obstruction and a full positive class. The raw graph bridge would add substantial formal infrastructure and reduce throughput across the parallel research tasks. The present package therefore records that route and completes the bounded paper/Lean correspondence.

## Other open directions

- Describe the entire exceptional six-caterpillar locus and all positive fibres, rather than one explicit component and sufficient rigidity charts.
- Obtain a stability bound away from exceptional configurations. Exact injectivity alone does not control numerical conditioning.
- Implement and assess a reconstruction algorithm for noisy normalized profiles, with a precise loss model and realizability checks.
- Confirm the metric weighting against the original Avni full text or author software. The primary TREE-QMC score implementation has a different empirical source of weights.
- Resolve other wQfit properties under sparse quartet sampling, zero weights, multifurcations, or conflicting quartet weights. The positive complete-profile theorems do not cover these regimes.
