# Prior-work audit: erdos2019-all.2

**Audit date:** November 30, 2026.  
**Outcome:** no earlier repository attempt at this linear-CFI construction and no literature answer to the linear-excess question was located. The result is marked **Claimed**, pending independent mathematical and priority review.

## Question and original meaning

The `questions.tsv` row is `erdos2019-all.2`, topic **Induced subtrees and decks**, source *Not all phylogenetic networks are leaf-reconstructible* by Erdős, van Iersel and Jones (2019), §5, p.1638, [DOI 10.1007/s00285-019-01405-9](https://doi.org/10.1007/s00285-019-01405-9).

The question asks whether counterexamples can have edge excess bounded by a linear function of their number of leaves. The original construction has excess `2^(r−1)(r−1)−2r` and its conclusion explicitly asks for a linear bound. The primary full text was read, including definitions, the binary conversion and the concluding question: [PMC6800874](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800874/).

The original paper defines its biconnected components as maximal **2-edge-connected** subgraphs. Its leaf cards retain edge multiplicities after suppressing degree-two vertices. The present construction respects that convention: both surviving neighbours of every deleted parent are distinct and nonadjacent, so no parallel-edge merger occurs.

## Repository search before this attempt

The audited main-tree snapshot was commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Its recursive GitHub tree response was untruncated. Main-tree filename and full-text searches covered the question identifier, source-title fragments, CFI, Cai/Fürer/Immerman, linear leaf-reconstruction, and parity/network combinations. No question directory or earlier attempt at the present construction was found.

GitHub PR searches for the exact `erdos2019-all` identifier and for `CFI` returned no matching attempt; the direct PR search for the identifier returned total count zero. Branch search for `erdos2019` returned no matching branch. Broader parity results were inspected and concerned different problems. The parent repository audit also inspected historical `COMBINATORICS_ROUND2` work and confirmed that it contained no linear-CFI leaf-reconstruction attempt.

These searches preceded creation of the present question directory and research branch. They complement the broader repository audit for the initial induced-subtree/deck selection; they are not restricted to existing main-tree directories alone. They do not exclude unpublished or private work.

## Literature search

Both available web search engines were used. Queries combined:

- `leaf-reconstructible`, `leaf reconstruction`, `linear`, `counterexample`, `excess`;
- the original title and authors with subsequent years;
- `phylogenetic`, `Cai Furer Immerman`, `CFI`, and `parity gadget`;
- the proposed `4r−10` count and variants of the question text.

The original article, its primary bibliographic records, author publication listings and related primary reconstruction literature were inspected. No subsequent paper answering the linear-excess question was located. This is a documented search conclusion, not a guarantee of priority.

### Established ingredient: CFI

Cai, Fürer and Immerman, *An optimal lower bound on the number of variables for graph identification*, Combinatorica 12 (1992),389–410, [DOI 10.1007/BF01305232](https://doi.org/10.1007/BF01305232), was read at its degree-three parity-gadget construction and even-flip lemmas (§6). A primary paper copy is available at [the University of Michigan PDF](https://vlsicad.eecs.umich.edu/BK/SAUCY/papers/opt.pdf).

The four-state/six-port local gadget and the even-parity automorphism mechanism are established results. The manuscript explicitly credits them. The draft's claimed contribution is the boundary-leaf and suppression adaptation with a complete proof for the actual uncoloured labelled graphs, yielding a linear-size family. A gadget-preserving isomorphism premise would not settle the original question and is not used.

### Related positive reconstruction work

Van Iersel and Moulton, *Leaf-reconstructibility of phylogenetic networks*, SIAM Journal on Discrete Mathematics 32 (2018),2047–2066, [DOI 10.1137/17M1111930](https://doi.org/10.1137/17M1111930), supplies earlier reconstruction results and context. The present family does not conflict with the previously known low-excess positive range: for r≥5 its excess is at least10.

## What this PR should say

The result is **Claimed**, not literature-answered. Its statement would fully answer the cited linear-excess existence question for every r≥4. The CFI ingredient is literature-known and must be credited. No prior repository attempt or published linear-excess answer was found. The Lean draft is source-reviewed and uncompiled; no kernel verification, external submission or acceptance is asserted.
