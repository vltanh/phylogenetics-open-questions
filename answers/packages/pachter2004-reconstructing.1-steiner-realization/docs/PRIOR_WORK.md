# Selection and prior-work audit

**Question selected:** `pachter2004-reconstructing.1`  
**Audit snapshot:** 29 November 2026 (client date). **Decision:** pursue the general
Steiner-weight finite reduction; credit the solved pairwise case explicitly.

## Repository search

The initial audit retrieved **all 285 pull requests**, including closed and
merged PRs, using four pages of `/pulls?state=all&per_page=100`. It searched
their titles and bodies for exact question IDs, source author/title variants,
and neighboring problem terminology. The initial checkout had **120 remote
branches**; root-directory inventories and branch names were searched as well.
The current main-tree directories and catalogue status fields were checked.
An environment reset removed that initial checkout; the saved PR snapshot and
exclusion results were restored. The replacement checkout had only two
remote references. `audit/repository-snapshot.txt` records this limitation.

The search index, question-status table and snapshot hashes are in `audit/`.
The full PR-body snapshot is retained in the shared audit work product; the
package's reproducible compact index records every PR title, URL and head.
No exact Pachter2004-reconstructing question directory, branch or PR approach was found. The broad `pachter2004` query also matched PR #228, but that is `pachter2004-parametric.2` (Pachter–Sturmfels tropical integration), a different source and problem; it is retained in the match snapshot.

Examples deliberately excluded from fresh work include:

| Question or family | Prior repository evidence |
|---|---|
| `parvini2020.4` | PR #105 |
| `huber2013.1` | PR #109 |
| `kleinman2012.1`, `.3` | PR #186 and #215 |
| `delucchi2020.1` | PR #214; sibling questions require separate overlap review |
| `guillemot2011.2` | PR #224 |
| `king2003.2` | PR #258; `.1` was also a previous research route |
| `steel2010.2` | PR #92; decisiveness also had multiple sibling routes |
| MinRS/MinIS | PR #86 and #93 |
| Leclerc supertree routes | PR #41 and #50; `.3`, `.4`, `.5` previously explored |
| BUILD/QFM and related approaches | PR #10 and prior parked QFM work |
| `bandelt1992.1` | PR #12 explicitly records an earlier Berry–Bryant resolution |
| Triplet-cover, clock-tree-cover, Fischer fixing-taxon | Existing branches/directories and PR work; excluded |

The complete exact-family table contains 132 theoretical questions, with
known approaches and exclusions marked. Pachter2004 was prioritized because
it is a long-standing unrestricted optimization problem, its repeated-argument
definition gives a useful exact input model, and a general finite reduction
would cover all finite Steiner demand families. Older Buneman formulations
were inspected but not misidentified with the already solved directed-tree
metric problem. Warnow1994 and separate consensus/kernel questions were
handled by parallel agents.

## Literature searches

Queries included exact title/author combinations and:

```
"generalized Hakimi Yau" Steiner realization
"Pachter" "Speyer" "Problem 2" realization
"optimal realization" "multiweights"
"Steiner" "distance-preserving" "minor"
"Graphlike families of multiweights"
"On graphlike k-dissimilarity vectors"
"On optimal realizations of finite metric spaces by graphs"
"Preserving terminal distances using minors"
"The Steiner problem in graphs"
"optimal realization" diversity Steiner
"Steiner diversity" "realization"
"diversities" "optimal realizations"
"diversity Steiner" "realization"
"Steiner diversity" "sparsifier"
```

Primary-source findings:

| Source | Inspected result and consequence |
|---|---|
| [Pachter–Speyer 2004, original preprint](https://arxiv.org/html/math/0311156v1) | Section 1 defines `D:X^m→R`, and Problem 2 asks for minimum total graph length. Repeated tuples specify all supports through size `m`. The later distinct-subset reconstruction theorem is a different input convention. |
| [Krauthgamer–Nguyen–Zondiner 2014](https://www.ccs.neu.edu/home/hlnguyen/papers/dpminor.pdf), [DOI](https://doi.org/10.1137/120888843) | Full Algorithm 1, Theorem 2.1 and Lemma 2.2 read. Retain consistent terminal geodesics and suppress degree-two nonterminals. Section 5, equation (5.1), explicitly preserves original vertex representatives and gives noncontraction. These operations do not increase total length. This is old pairwise work, used as an explicit external theorem. |
| [ICALP2012 precursor](https://www.wisdom.weizmann.ac.il/~robi/papers/KZ-DPminor-ICALP12.pdf) | Its introduction notes the straightforward fourth-power upper bound may be folklore. No novelty is claimed for that argument. |
| [Imrich–Simões-Pereira–Zamfirescu 1984](https://doi.org/10.1016/0095-8956(84)90009-1) | Original paper inspected for pairwise optimal-realization existence and boundedness. Those are not new. |
| [Dress 1984](https://doi.org/10.1016/0001-8708(84)90029-X) | Known tight-span/optimal graph background; the pairwise fourth-power route is credited. No new claim to pairwise existence or compression. |
| [Althöfer 1988](https://doi.org/10.1007/BF02187901) | Publisher abstract explicitly states NP-completeness of optimal realization for integral metrics. The general-family hardness statement in this draft uses that published `m=2` result; the original reduction was not re-formalized or rederived. |
| [Baldisserri–Rubei 2014](https://flore.unifi.it/handle/2158/773645), [preprint](https://arxiv.org/abs/1211.0423) | Recognition for distinct `(n−1)`-subset weights, with hidden vertices permitted. This does not state the general unrestricted optimum for the repeated-argument input. |
| [Baldisserri–Rubei 2016, v3](https://arxiv.org/abs/1606.09183) | PDF read; its graphlike-family characterization is for a graph whose vertex set equals the specified set `X`. Its tree characterizations are also credited. It does not supply arbitrary hidden-vertex minimum-total-length optimization. |
| [Dreyfus–Wagner 1971](https://doi.org/10.1002/net.3230010302) | Publisher gives the exact Steiner algorithm and its running time. The verifier uses this published algorithm; no new DP is claimed. |
| [Bryant–Tupper, Hyperconvexity and tight-span theory for diversities](https://doi.org/10.1016/j.aim.2012.08.008), [primary author preprint](https://www.sfu.ca/~pft3/PUBLICATIONS/diversity.pdf) | Inspected Section 6 of the November 2010 author preprint. Its diversity Steiner problem minimizes a **single tree whose subset values dominate** the input, and Theorem 6.3 embeds such optima into the diversity tight span. The exact graph realization problem here requires simultaneous equality and permits cycles; the inspected theorem does not settle it. |
| [Bryant–Tupper, Diversities and the Geometry of Hypergraphs](https://dmtcs.episciences.org/articles/2080) | Source introduces Steiner and hypergraph Steiner diversities and studies embeddings, tree packing and hypergraph cuts. The inspected abstract and definitions do not state the exact hidden-vertex minimum-total-length realization theorem. |

No inspected source states the exact protected-Steiner-witness transport plus
the unrestricted finite realization application. This is an evidence-based
novelty assessment, not a guarantee that no equivalent theorem exists.

## Exact dependency distinction for the PR

**Already answered in literature:** the `m=2` optimal-realization complexity,
existence/boundedness questions, pairwise fourth-power compression, exact
Steiner DP, and specific graphlike higher-dissimilarity recognition problems.

**Claimed extension:** protecting at most `sum(|A|-2)` internal witness sites
reduces any finite Steiner demand family to the published pairwise interface,
giving the bound `s+s^4` without increasing total length.

**Not claimed:** a new pairwise theorem, fixed-order `m≥3` hardness, a practical
polynomial reconstruction algorithm, or a kernel-verified graph-level
complexity proof. The sharper direct bound in the checkpoint remains Partial.
