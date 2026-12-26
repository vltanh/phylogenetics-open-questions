# Checkpoint: exact near-equilateral reduction

Let r = ℓ−1 ≥ 3, t ≥ 2, N = tr, and λ = N−r+1. Input is a simple graph G on N vertices. There is one one-letter string for each vertex and one additional one-letter string h. The gap is a separate symbol. Fix any integer D ≥ 2. Distances are zero on the diagonal, D from h or the gap to any other symbol, D+1 between adjacent graph vertices, and D+2 between nonadjacent graph vertices. Thus every positive distance is in [D,D+2] and the triangle inequality holds. The alphabet and metric table are supplied with the instance.

An ℓ-star guide consists of a center and a partition of the other N vertices into t groups of r. Communication weights are λ on center edges and 1 on within-group edges, exactly as in Pevzner's 2000 book §§7.3–7.5. Use twice the usual score to avoid division: spoke terms get coefficient 2λ and within-group ordered pairs get coefficient 1.

Every guide's optimal alignment is the common one-column alignment: separating any two letters costs 2D, which is at least their substitution distance. Put M=N(r−1), the number of ordered within-group pairs, and B=2λND+(D+1)M. A hub-centered guide has score B+b(P), where b(P) counts ordered nonedges inside its groups, so 0≤b(P)≤M.

For ANY nonhub center, the spoke sum is at least N(D+1)−1. The hub occurs in one leaf group, and exactly 2(r−1) ordered internal pairs involve it, so the internal sum is at least (D+1)M−2(r−1). The total is at least B+2N(N−r). Since N≥2r, 2N(N−r)>M. Thus every nonhub guide is strictly worse than every hub guide, regardless of alignment.

Consequently the exact optimum is B + min_P b(P). The optimum equals B iff G has a K_r-factor. This gives NP-completeness for every fixed ℓ≥4, all strings of length exactly one, and any fixed D≥2. Setting D=2q+3 makes the positive-distance ratio at most 1+1/q. The reduction has no empty strings, no padding gadgets, no assumptions about which center an optimizer chooses, and no unproved alignment bridge.

The general intractability of optimal ℓ-star selection is prior art (Jiang's lecture notes explicitly say it for ℓ>3). The new draft claims only this restricted exact reduction, not a first general NP-hardness theorem. Bafna–Lawler–Pevzner's balanced-star approximation already bypasses exact guide optimization. The ordinary SP alignment on these strings is trivial; hardness is solely for selecting the communication-weighted guide. The Θ(N²) baseline prevents an automatic multiplicative APX-hardness transfer.

Formalization underway: actual finite graph, guide permutation, one-letter alignment cells, exact pair-score formula, metric proof, hub forcing for all guides, exact threshold equivalence, and concrete clique-factor correspondence. K_r-factor NP-hardness is cited background, not a Lean axiom or a claimed kernel proof of complexity classes.
