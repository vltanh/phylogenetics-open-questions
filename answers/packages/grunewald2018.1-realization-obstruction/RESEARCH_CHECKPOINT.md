# Research checkpoint

## Completed mathematical claims

1. **Original question false.** For every m >= 4, form H_m from a cycle C_m by adding a private vertex to each edge, adjacent to its endpoints. Then v=2m, e=3m and t=m; every edge is in exactly one triangle. The triangular blocks are a strict 2-tree decomposition and meet pairwise in at most one vertex. Deleting a cycle vertex leaves a core path, with every added vertex still attached; deleting an added vertex leaves the core cycle. Therefore H_m is 2-connected. Since m < 2m-2, it cannot support any binary-tree triplet cover.
2. **Stronger repair still false.** Glue KG(6,2) and H_4 at two nonadjacent vertices in each. The graph has v=21, e=57 and t=19=v-2, with the same strong block conditions. The 15 triangles in KG(6,2) use only 15 vertices, violating Hall surplus.
3. **Correct count.** Any 2-tree decomposition has e=2q+m, q=sum(block size-2). Strictness identifies q with the total triangle count; it does not identify q with v-2.
4. **Known exact replacement.** Coverage + t=n-2 + Hall surplus characterizes minimal sparse-cover graphs by Dress–Steel. This criterion already appears in the repository and is not claimed as new.
5. **Computable test.** O(n^4) elementary recognition via deletion of all vertex pairs and augmenting paths. Negative Hall witnesses are returned. No optimality or tree-construction claim.

## Checks completed

Both literal graphs, all vertex-deletion rank/parent arrays, and the Hall witness were checked by a second agent. Python verifies necklace lengths 4–20 and all 4,972 triple families of size n-2 on n=3,4,5,6 for the Hall/matching equivalence. Twelve independent Palomar statement pairs are synchronized.

## Deliberately uncompleted formal work

Lean compilation was not requested and has not been run. Full tree-median/restriction formalization, general modular-cycle connectivity, and a Lean refinement of the Python matcher remain outside the draft's stated scope. The external tree theorem is an explicit parameter, never an axiom or a replacement definition.

## Prior candidate parked: warnow1994.3

The question asks whether k complete r-state characters on n species can be tested for compatibility in O(C_r n^2 k). Kannan–Warnow (1997), *A fast algorithm for the computation and enumeration of perfect phylogenies when the number of character states is fixed*, gives O(4^r n k^2). Jansson's 2016 author survey lists the n^2 k bound for r <= 4 and the general bound for r >= 5. One cannot substitute k <= n without proof. In particular, compatible distinct 3-state examples with Theta(n^2) columns occur in Gysel–Lam–Gusfield (2012), so duplicate compression alone is not enough.

No exact n,k improvement or hardness result was established. This question was parked to prioritize throughput; no PR is proposed for it. Relevant source leads: Kannan–Warnow (1997) fixed-state algorithm, Jansson (2016) perfect-phylogeny survey, and Gysel–Lam–Gusfield (2012) three-state compatibility work. Recheck the complete statements before relying on this checkpoint for a publication.

Bandelt1992.1 was excluded immediately after finding prior repository PR #12.
