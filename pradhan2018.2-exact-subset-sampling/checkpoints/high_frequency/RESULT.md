# High-frequency PPM: exact sampling with arbitrarily many positive profiles

**Research checkpoint (2026-11-30), not yet part of the 39 Lean/Palomar targets or the archive. Status: Partial.** This extension is mathematically argued and independently enumerated, but not Lean-compiled or peer reviewed.

## Result

Use labelled, noiseless perfect-phylogeny mixture trees with a designated observed root and the usual child-frequency-sum inequalities. Suppose every nonzero frequency vector has **every coordinate strictly greater than 1/2**, and the remaining z mutations have zero vectors. Let q≥1 be the number of positive mutations. Collect the positive labels in equal-profile groups P_0,...,P_(t-1) of sizes a_i, with the fixed root in P_0.

A solution exists exactly when the distinct positive frequency profiles form a coordinatewise nonincreasing chain, starting with the root profile. Every positive mutation then lies on a single root-starting path, with freely permutable labels within equal-profile groups (the root remains first). All zero vertices form arbitrary rooted forests attached to the q positive vertices.

The exact count is

```
((a_0 - 1)! * product_{i=1}^{t-1} a_i!) * G(q,z)
G(q,0) = 1
G(q,z) = q*(q+z)^(z-1), z>0.
```

**Proof.** Two positive children of one parent would have a coordinate sum exceeding 1, impossible because all parent frequencies are at most 1. A zero-profile vertex cannot parent a positive-profile child. Therefore the positive vertices form one directed path, with every successive profile dominated by its predecessor. Conversely, any nonincreasing profile path satisfies the inequalities. This proves feasibility and the equal-profile permutation factor. Removing the zero vertices leaves the same path. Grafting zero-only rooted components to any positive vertex is bijective with all completions of that path, since zero-profile children never change a frequency sum. Contracting the q positive vertices to a super-root gives a tree on z+1 vertices, with q choices of actual positive parent for every super-root edge. Weighted Cayley/Prüfer enumeration yields q(q+z)^(z-1).

**Exact sampler.** Uniformly permute positive labels inside each equal-profile class (root fixed first). Generate a Prüfer word of length z-1 on the z zero labels and the super-root, choosing the super-root with weight q and each zero label with weight 1. Decode and attach each super-root neighbor independently to a uniformly chosen positive vertex. For an undecorated tree of super-root degree d, its Prüfer probability is proportional to q^(d-1); dividing by q^d decorations makes every fully labelled solution equiprobable. No rejection or exponential subset tables are needed.

The implementation uses exact rational arithmetic, with O(mq+q log q) preprocessing comparisons/arithmetic and O(q+z log(z+1)) operations per draw. These are operation counts, not bit complexity. The model does not include noisy frequencies or extra label-dependent child restrictions. This result extends to arbitrarily many distinct positive profiles, unlike the earlier two-profile theorem.

## Checks and formal boundary

Independent enumeration verified **5,864** small matrices/root choices, comparing **7,608** feasible trees, as well as **6,540** sampled outputs. A 30,000-distinct-positive-profile regression completed. The reproducible reference script is high_frequency.py; verify_high_frequency.py contains an independent exhaustive oracle.

The special case is **not yet represented by Lean targets**, the paper PDF, or the existing Palomar archive. The original practical sampling question remains Partial, and specialist novelty review remains open.
