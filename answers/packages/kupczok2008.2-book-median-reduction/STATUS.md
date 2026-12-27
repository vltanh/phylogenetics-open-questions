# Status: Claimed

**Question:** `kupczok2008.2`, Kupczok, von Haeseler and Klaere (2008), Section 5, page 589.

> Find a closed formula, or a method avoiding a search over the whole tree space, for the median tree of a set of trees under the geodesic distance.

## Claimed scope

The result now covers arbitrary finite BHV samples on a fixed leaf set, rooted or unrooted, including nonbinary trees, zero lengths, optional pendant lengths, arbitrary nonnegative weights, and zero-weight or empty samples. It gives a polynomial-size global mixed-integer second-order cone formulation, plus a finite exact real-algebraic solution procedure for rational input. Model construction does not enumerate tree topologies, multivistal cells, or support sequences.

The claim answers the exact-method branch of the original question. It does not claim a radical formula, polynomial optimization time, or that solving a mixed-integer model involves no combinatorial search. The theoretical exact backend uses standard real quantifier elimination and algebraic sampling; the executable prototype implements conic candidate generation, exact rational replay, and exact rational threshold queries.

## Evidence and remaining validation

A five-leaf instance outside the old orthant-book support class has independently replayed rational primal and global dual certificates with common objective 10. The general proof constructs a compact nonempty model and proves soundness and exact lifting for every admissible competitor. Its classical geometric input is the published support-geodesic bound of at most `d + 1` affine legs.

All 15 numbered results are matched by 45 original Lean targets, now accepted by the Lean and NanoDa Comparator kernels. The pinned build and transitive axiom audit of all 571 development declarations pass. External mathematical review and independent publication-priority review remain pending. The label **Claimed** is deliberate; this is a research claim, not an accepted solution.

## Formal boundary and remaining work

The global formulation covers arbitrary fixed-leaf-set samples; the book theorem is a special-case acceleration. Published BHV support completeness is the explicit `ShortGeodesics` hypothesis in Lean, and split-orthant identification remains cited geometric background. Standard real quantifier elimination and algebraic sampling supply the theoretical exact backend and are not implemented in Lean. These boundaries remain explicit after kernel verification. Independent publication and mathematical review are still needed; this unpublished result stays Claimed.
