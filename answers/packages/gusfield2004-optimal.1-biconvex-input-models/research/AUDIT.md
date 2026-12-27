# Input models and prior results

## Original passage

- Gusfield, Eddhu and Langley, *Optimal, efficient reconstruction of phylogenetic networks with constrained recombination* (2004), §3.1, journal p. 189. DOI: <https://doi.org/10.1142/S0219720004000521>.
- Author-hosted preprint: <https://csiflabs.cs.ucdavis.edu/~gusfield/exfinalrec.pdf>, PDF page 13 (zero-indexed 12), immediately after Theorem 3.1.
- The passage measures the displayed quadratic bounds using the number of graph vertices but does not name the representation. It concerns biconvex recognition and minimum node cover of the conflict graph. It does not establish an `O(v)` adjacency-entry algorithm, and does not explicitly conjecture an entry-query bound.
- The companion paper *The Fine Structure of Galls in Phylogenetic Networks*, §4.1, similarly discusses fast site consistency. DOI: <https://doi.org/10.1287/ijoc.1040.0099>; author PDF <https://csiflabs.cs.ucdavis.edu/~gusfield/informs.pdf>.

## Positive result already in the literature

1. Booth–Lueker (1976), *Testing for the consecutive ones property, interval graphs, and graph planarity using PQ-tree algorithms*, JCSS 13, 335–379. DOI <https://doi.org/10.1016/S0022-0000(76)80045-1>. The consecutive-ones test is linear in input size. Testing the two sides yields biconvex recognition.
2. Lipski–Preparata (1981), *Efficient algorithms for finding maximum matchings in convex bipartite graphs and related problems*, Acta Informatica 15, 329–346. DOI <https://doi.org/10.1007/BF00264533>.
3. Abbas–Stewart (2000), *Biconvex graphs: ordering and algorithms*, Discrete Applied Mathematics 103, 1–19, §3. DOI <https://doi.org/10.1016/S0166-218X(99)00217-6>. This primary paper explicitly describes the preceding paper's `O(v+e)` recognition/ordering and matching bounds. The alternating-reachability cover conversion needs another `O(v+e)` pass.
4. Steiner–Yeomans (1996), *A linear time algorithm for maximum matchings in convex, bipartite graphs*, Computers & Mathematics with Applications 31(12), 91–96. DOI <https://doi.org/10.1016/0898-1221(96)00079-X>. Relevant compact-input matching precedent, not a new result here. The manuscript does not conflate its representation with adjacency-entry access.

Thus the conventional adjacency-list version of the catalogue question was already answered before 2004. No publication-priority claim is made for the classical algorithms.

## Searches for the remaining input-access statement

Queries included:

- `"biconvex" "query complexity"`
- `"biconvex" "adjacency matrix" "lower bound"`
- `"chain graphs" "vertex cover" "queries"`
- `"Gusfield" "bi-convex" "conjecture" linear`
- `"convex bipartite" "minimum vertex cover" "linear"`

The search located no direct statement of the sparse connected families used here. Indistinguishability and matching lower certificates are standard arguments. The search provides no guarantee of priority.
