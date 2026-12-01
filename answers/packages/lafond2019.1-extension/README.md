# A quartet median can miss every plurality on any number of taxa

**Claimed for `lafond2019.1`.** For every number of taxa at least five, a profile of complete unrooted binary trees has a unique quartet-consensus optimum that displays the strictly second-most frequent resolution on every four-set. One profile gives every topology positive multiplicity. A separate construction uses at most 393216 n¹⁷ trees. See the [paper](docs/paper.pdf) and [TeX source](docs/paper.tex).

Lafond and Scornavacca's original five-taxon example appears in Theorem 13 of the published conference paper, Appendix B.2, pp. 28:17–18. They ask for every larger number of leaves. The source uses two strict comparisons against alternative resolutions. A unique optimum avoiding every dominant quartet satisfies the source quantifier over all optima. [CPM paper](https://doi.org/10.4230/LIPIcs.CPM.2017.28) · [Journal version](https://doi.org/10.1016/j.tcs.2018.10.005)

The [earlier project checkpoint](docs/checkpoint.md) proposed the five-taxon block construction, signed quartet-isolation gadget and full-support conversion. It described the arbitrary-size proof as open at that stage. The paper completes the restriction and caterpillar-forcing proofs and gives an affine construction with polynomial profile size. It also shows how to realize any integer quartet objective by actual tree frequencies while preserving every optimum. Searching the catalogue and the all-state GitHub PR index for the question ID located the checkpoint in #48. The ASTRAL approximation result in #267 concerns a different question. Primary-source searches for the paper, the quartet median formulation and strictly dominant quartets located the five-taxon example. [Checkpoint PR](https://github.com/vltanh/phylogenetics-open-questions/pull/48) · [ASTRAL PR](https://github.com/vltanh/phylogenetics-open-questions/pull/267)

## Lean source bridge

A presentation in `Shape n` is a rooted full binary tree. Its leaf list contains every label exactly once. Suppressing the artificial root gives an unrooted binary topology. Conversely, subdividing any edge of an unrooted binary tree and ordering the two children at each vertex gives a presentation. A tested cluster is the leaf side of a child edge, with either orientation permitted. An edge separating two pairs witnesses exactly the displayed quartet. Rooting or exchanging children therefore preserves the quartet code.

`Topology n` consists of realizable quartet codes with a complete presentation as witness. For n ≥ 4 a code determines the labelled topology. A pair of leaves forms a cherry exactly when it is grouped on every four-set containing that pair. If the path between the two leaves has distinct internal endpoints, leaves hanging off the path at its two ends witness a contrary quartet. Delete one member of a detected cherry, recover the restricted tree inductively, then reinsert that leaf beside its partner. The unique three-leaf tree starts the induction. This justifies using equality of quartet codes for uniqueness in the statement. The profile is a multiset so repeated inputs are counted. Quartet indices are increasing four-tuples, which count each four-set exactly once.

The [Lean library](lean/QuartetDominance/Results.lean) states both alternatives of Theorem 1, signed isolation (Lemma 2), uniform balancing through a prescribed topology (Lemma 3), and both realizations in Theorem 4. The polynomial runtime argument is in the manuscript. Every one of the six library proofs remains a `sorry`. The six Challenge placeholders are intentional. The Solution refers directly to the library. Lean elaboration, axiom audit, Comparator and registry preflight were deferred.

## Checks and reproduction

From the question directory, run the following.

```sh
python3 check.py
python3 checks/affine_balance.py
python3 lean/scripts/sync_challenge_defs.py --check
latexmk -pdf -interaction=nonstopmode -halt-on-error docs/paper.tex
```

The checkpoint enumeration ran on all 15, 105, 945 and 10,395 binary topologies at n = 5, 6, 7 and 8. The respective weighted-score gaps were 12, 31, 70 and 139. At n = 5, 6 and 7 the check builds full-support profiles and verifies every resolution count. Those profiles use an additional factor of three in the signed deviations, which preserves every comparison. The affine check uses all 24 permutations in each of 375 stabilizer orbits on the same four taxon counts (9,000 orbit elements) and checks the three counts are eight each. It exercises three translations per four-set. The general group argument is in Lemma 3.

The four-page PDF built with pdfLaTeX. The Palomar v0.4 metadata schema check, static source inspection and shared-definition check passed. The [standalone Palomar archive](palomar-source.tar.gz) extracts to a Lake project with its toolchain, locked dependencies, manuscript and sources. Its checksum is in [SHA256SUMS](SHA256SUMS).

The-Anh Vu-Le directed the research and maintains the catalogue. Lafond and Scornavacca supplied the problem and its five-leaf answer. The project checkpoint supplied the credited construction. OpenAI Codex wrote the new proof, manuscript, tests and Lean draft. A second Codex agent checked the overlap positions, LCA chain, signed gadget, affine balance argument and profile-size bound. Human review remains pending.
