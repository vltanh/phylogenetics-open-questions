# Combining search heuristics and likelihood implementations

Stamatakis's 2006 Results and Discussion, p. 2689, proposes combining ideas from several competing programs. The preceding sentences point to technical implementation improvements and the potential of PhyML-SPR. The comparison concerns search time, memory and likelihood on its alignments. It gives no formal ranking of individual components. [Original paper](https://doi.org/10.1093/bioinformatics/btl446)

| Component | Evidence of integration |
| --- | --- |
| RAxML starting trees | IQ-TREE's *Initial Tree Generation* uses RAxML's parsimony-start strategy before ranking and refining the initial trees. |
| PhyML local improvement | IQ-TREE's *Hill-Climbing NNI* builds on PhyML's simultaneous nearest-neighbor interchanges. It evaluates local branch lengths, filters conflicting moves and repeats in a restricted neighborhood. |
| IQPNNI search structure | IQ-TREE's Discussion, pp. 271–272, credits earlier alternation of randomized and deterministic steps, including IQPNNI. In IQPNNI the random step removes and reinserts taxa by quartet puzzling. IQ-TREE uses random nearest-neighbor interchanges followed by a climb. |
| Likelihood implementation | IQ-TREE incorporated the Phylogenetic Likelihood Library into the expensive local search. Flouri et al., *Experimental Results: IQ-TREE*, Fig. 3, compare the integrated engine to the pre-integration version. The SSE3 median speedups on their TreeBASE alignments were 3.8 for DNA and 2.2 for proteins. |

[IQ-TREE, Fig. 3 and Materials and Methods](https://doi.org/10.1093/molbev/msu300) · [IQPNNI, Combined Algorithm](https://doi.org/10.1093/molbev/msh176) · [Likelihood library, Fig. 3](https://doi.org/10.1093/sysbio/syu084)

IQ-TREE 1 source at `929aa69f1f3a86879c9486a519cc513bed073ca9` exposes the PLL build option and passes local NNI to the library when that mode is selected. These anchors verify the call path; no speed comparison was rerun. [Build setup](https://github.com/iqtree/iqtree1/blob/929aa69f1f3a86879c9486a519cc513bed073ca9/CMakeLists.txt#L224-L230) · [NNI dispatch](https://github.com/iqtree/iqtree1/blob/929aa69f1f3a86879c9486a519cc513bed073ca9/tree/iqtree.cpp#L2901-L2925)

A separate synthesis merged the original RAxML and ExaML code lines. In RAxML-NG, the RAxML search acquired ExaML's fine-grained parallelization, compressed input, checkpointing and load balancing. The same paper describes separating the numerical and likelihood libraries for reuse. [RAxML-NG, Introduction and §§2.5 and 2.7](https://doi.org/10.1093/bioinformatics/btz305)

Ayres et al. report integration of the BEAGLE likelihood API into both GARLI and MrBayes, alongside BEAST. This is shared likelihood infrastructure. It leaves GARLI's genetic search and MrBayes's posterior sampler as distinct algorithms in their respective clients. The BEAGLE project describes GARLI support as experimental or under development. The 2012 paper documents a historical integration. [BEAGLE, Conclusion](https://doi.org/10.1093/sysbio/syr100) · [BEAGLE project overview](https://beagle-dev.github.io/)

The partial outcome here is a demonstrated combination of search ideas and engineering improvements. A unified implementation of all five programs' search or sampling machinery and evidence of a uniformly superior combination remain open in the checked sources. The related [PR #1166](https://github.com/vltanh/phylogenetics-open-questions/pull/1166) evaluates the narrower PhyML question about genetic-style search with hill climbing.

Stamatakis posed the question. The cited authors developed and tested the software. vltanh and OpenAI Codex curated the sources and traced the implementation.
