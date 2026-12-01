# Selection and literature audit

Audit date: November 29, 2026 (America/Chicago).

## Repository exclusion

Starting base: `0960bcc7ac47dc7e28b8be676aaefecac5665507` (`origin/main`).
The supplied `questions.tsv` has 317 theoretical rows in the exact family `Combinatorial reconstruction`.

The main tree and all fetched remote top-level directory trees were scanned for `gusfield2004-optimal`, `wang2001`, `galled`, and `biconvex`. No existing draft directory for this question was found. Older work on different Gusfield questions was excluded as a potential source of false matches.

The following history-content checks returned no commits:

```sh
git log --all --format='%h %s' -S 'gusfield2004-optimal.1' -- '*.md' '*.tex' '*.lean'
git log --all --format='%h %s' -G 'biconvex|bi-convex' -- '*.md' '*.tex' '*.lean'
git log --all --name-only --pretty= -- '*gusfield2004*' '*wang2001*'
```

The parent's snapshot of all 286 PRs (open and closed, including bodies) had no `gusfield2004-optimal` match. Main-branch `questions.tsv` already recorded partial literature pointers, but had no draft. Catalogue descriptions alone were not treated as prior research attempts.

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

Thus the conventional adjacency-list version of the catalogue question was already answered before 2004. The paper and PR must say this explicitly. No publication-priority claim is made for the classical algorithms.

## Searches for the remaining input-access statement

Queries included:

- `"biconvex" "query complexity"`
- `"biconvex" "adjacency matrix" "lower bound"`
- `"chain graphs" "vertex cover" "queries"`
- `"Gusfield" "bi-convex" "conjecture" linear`
- `"convex bipartite" "minimum vertex cover" "linear"`

No retrieved source stated the exact sparse connected one-entry families or their finite-randomness bounds. This is evidence of an audit, not a guarantee of novelty. Indistinguishability and matching lower certificates are standard techniques. The proposed contribution is an elementary precise clarification of a catalogue ambiguity, with explicit small-optimum witnesses and a source-reviewed formal package.

## Other initially screened questions

| Question | Decision |
| --- | --- |
| `gusfield2004-optimal.4` | Already answered by Dan Gusfield, *Optimal, efficient reconstruction of root-unknown phylogenetic networks with constrained and structured recombination*, JCSS 70 (2005), 381–398, DOI <https://doi.org/10.1016/j.jcss.2004.12.009>. Do not rediscover as an open result. |
| `gusfield2004-optimal.5` | Missing-data galled-tree imputation has prior ILP work in Gusfield's materials. Broad complexity was not settled during this screen; no new claim or draft is made for it. |
| `wang2001.1` | General minimum-recombination approximation remains a broad optimization target; no claim or partial theorem developed during this screen. |

## Unresolved interpretation

The new lower bound is for separately queried adjacency entries. It does not exclude fast methods from neighbor lists, degrees, compact endpoints, ordered galls, exact edge counts, or the original binary sequence data. The authors' intended stronger representation is not inferred. For that reason the result is labelled an input-model characterization, not a newly solved end-to-end reconstruction problem.

## Integration source review (1 December 2026)

The complete original published paper in the catalogue collection was read directly. Page 189 counts m graph nodes and leaves the representation unspecified. Primary publisher text of Abbas–Stewart(2000), Section 3, was inspected: it explicitly credits Lipski–Preparata with O(v+e) recognition/ordering and maximum matching. That evidence confirms input-size bounds and is not a full resolution of the source's node-linear conjecture. The earlier background pointer remains qualified.

The current canonical drafts were checked for the question ID, biconvex input-access bounds and the explicit promise families. No duplicate whole contribution was located. Original archive copies are provenance, not separate results. Bounded online searches of biconvex query complexity, adjacency-entry lower bounds, chain-graph cover queries and the source conjecture found no direct published complete answer to the unspecified-model question. No novelty guarantee is asserted.

The coordinated decision is **Partial** integration: retain and verify all original oracle targets, preserve the literal source question and leave its original PR open. No silent change of target or complete Literature/Solved classification is made. Classical O(v+e) algorithms and the standard indistinguishability technique remain credited background.
