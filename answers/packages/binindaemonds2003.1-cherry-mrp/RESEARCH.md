# Question selection and prior-work audit

Audit date: 30 November 2026. Question: `binindaemonds2003.1`,
*MRP supertree construction in the consensus setting*, Bininda-Emonds (2003),
Section 4, p. 240, DOI [10.1090/dimacs/061/16](https://doi.org/10.1090/dimacs/061/16).

The question asks for a relationship between MRP output clades and properties
of the source clades. The catalogue already describes the general question
as partly answered. Our claim is therefore **Partial** overall: a positive
characterization for the unbounded class of fully sampled, partially resolved
source trees whose proper nonsingleton clades all have size two.

## Repository audit before selecting this target

The working base is `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The initial complete API inventory contained 286 open/closed PRs; the parent
agent subsequently refreshed to 325 PRs and reported no overlap with the
selected question. Exact ID and semantic searches included the title/body
terms `binindaemonds2003`, `baum1992`, `ragan1992`, cherry-only, cherry profile,
pair-character, MRP consensus and weighted matching.

A content scan of all 309 locally fetched origin refs examined Markdown,
Lean, LaTeX and Python files for the exact question ID and the related terms
`cherry[- ](only|clade|profile)`, `pair[- ]character` and `weighted matching`.
The few semantic hits concerned unrelated network-estimation, cherry-picking,
forest-constraint, and fixed-tree parsimony results. No existing attempt at
this question or the specific MRP/matching characterization was found.
The existing `fischer2010.1-binary-ncm-conflict` paper uses the classical
one/two-change pair-character fact in a four-taxon likelihood/parsimony
comparison; we reuse this background, not claim it as new. It does not give
the weighted MRP profile, matching, clade-constraint or all-optima results.
The catalogue row itself and citations to the original paper are not prior
attempts to solve it.

We excluded nearby candidates that had already been approached:

- `wilkinson2007.1`, `.2`, `.3`, `.6` already had repository work.
- `wilkinson2007.4`/`.7` overlap with published quartet counterexamples and
  the existing `.6` audit. In particular the repository notes the
  Lafond–Scornavacca (2017) Theorem 14 / Appendix B.2 obstruction.
- `steel2000-supertrees.2`/`.4` had been considered and parked in PR #169's
  `RESEARCH.md`, after auditing consistent-supertree counting, known rooted
  strict-consensus algorithms and SIESTA. They were not reused.

This target was preferred because a small parsimony lemma leads to an exact
polynomial algorithm and a complete all-clades/all-optima characterization
for a nontrivial input class. It answers the original positive-characterization
direction more directly than another counterexample to general MRP.

## Literature examined and what is already known

1. **Bininda-Emonds (2003)**, DOI above. The publisher's volume listing,
   catalogue quotation and indexed author-PDF abstract/discussion identify
   the question. The author PDF is at
   [cibiv.at](https://www.cibiv.at/~hschmidt/dorn/refs/bininda2003b.Bioconsensus2002.pdf).
   Direct full-PDF retrieval failed in this session; full-text access to this
   original chapter is a remaining bibliographic limitation.
2. **Goloboff (2005)**, *Minority rule supertrees? MRP, Compatibility, and
   Minimum Flip may display the least frequent groups*,
   [10.1111/j.1096-0031.2005.00064.x](https://doi.org/10.1111/j.1096-0031.2005.00064.x).
   The publisher abstract and institutional-repository PDF were inspected,
   including the MRP examples and concluding discussion. Minority and
   unsupported output clades are established phenomena. Our example does
   not claim to discover them. The PDF text was searched for matching,
   cherry and two-taxon terminology; no cherry-weight matching theorem was
   located. Institutional copy:
   [CONICET](https://ri.conicet.gov.ar/server/api/core/bitstreams/e4ddf98c-b7d3-4164-a4d6-d0e00e8289c4/content).
3. **Wilkinson, Cotton, Lapointe and Pisani (2007)**, *Properties of Supertree
   Methods in the Consensus Setting*,
   [10.1080/10635150701245370](https://doi.org/10.1080/10635150701245370).
   General axiomatic behavior and failures were screened as prior work.
   The proposed result is not a claim that general MRP obeys majority rule.
4. **Fischer and Hendriksen (2025)**, *A survey of the monotonicity and
   non-contradiction of consensus methods and supertree methods*,
   [10.1016/j.dam.2025.02.007](https://doi.org/10.1016/j.dam.2025.02.007),
   [arXiv:2102.04502](https://arxiv.org/abs/2102.04502).
   General MRP/MRC and refinement facts are background. The parent agent
   also screened this source independently. No claim of new general
   refinement stability is made.
5. **Brinkmeyer, Griebel and Böcker (2011)**, *Polynomial Supertree Methods
   Revisited*, [10.1155/2011/524182](https://doi.org/10.1155/2011/524182),
   [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC3249592/), Section 3.5.
   This fixes the standard Baum–Ragan/reversible-Fitch convention used here.
   Missing-taxon matrices are outside our theorem.
6. **Scotland and Steel (2015)**, *Circumstances in Which Parsimony but not
   Compatibility will be Provably Misleading*,
   [10.1093/sysbio/syv008](https://doi.org/10.1093/sysbio/syv008),
   [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC4395848/).
   One-change character/split compatibility and compatible cluster
   representations are classical. Their first discovery is not claimed.
7. **Galil (1986)**, *Efficient algorithms for finding maximum matching in
   graphs*, [10.1145/6462.6502](https://doi.org/10.1145/6462.6502), and
   [NetworkX's official weighted matching documentation](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.matching.max_weight_matching.html).
   Edmonds-style blossom optimization, the cubic arithmetic-operation bound
   and exact integer behavior are credited implementation background.

Targeted primary-source searches combined MRP/matrix representation with
parsimony with `matching`, `maximum weight matching`, `cherries`, `two ones`,
`two taxa`, `2-splits`, `clade characterization` and `strict consensus`.
The general source-tree relationship is not fully answered by the inspected
literature. No explicit treatment of the exact cherry-class clade-penalty and
binary strict-consensus characterization was located. Search failure does not
establish publication priority; the basic reduction is elementary and may be
folklore. Specialist review is still required before asserting novelty.

## What this package establishes

The paper gives the exact matching identity, all optimal trees, all proper
clade forcing penalties, pair exclusion penalties and strict consensus. It
proves these answers persist for binary output trees, with a constructive
avoiding-refinement argument. The executable turns the characterization into
an exact rational-weight solver. The Lean draft includes literal changing-edge
parsimony and the source-profile aggregation/realization bridges.

## Remaining problem and next direction

General MRP remains outside this result: larger source clades, arbitrary
resolved source trees and missing taxa. A character with three or more ones
can have more than two possible parsimony costs; hence it is not captured by
an all-or-nothing matching reward. Missing taxa also change the character
extension problem. Extending the theorem requires analyzing those costs,
rather than assuming the current pair formula remains valid.

The next useful target is a rigorously delimited larger-clade class with a
tractable compatibility structure, or a precise hardness boundary for such
extensions. No new hardness theorem is claimed here. Completing Lean
elaboration/kernel validation and resolving publication-priority uncertainty
are the immediate review tasks.
