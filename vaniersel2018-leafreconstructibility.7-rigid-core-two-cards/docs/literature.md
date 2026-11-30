# Literature audit

Audit performed during the November 29 research session; final search refresh on **2026-11-30 UTC**. Primary sources were used for mathematical claims. A negative search finding is not a proof of novelty.

## Original question and nearby results

**L. van Iersel and V. Moulton (2018), _Leaf-Reconstructibility of Phylogenetic Networks_, SIAM J. Discrete Math. 32, 2047–2066.** [DOI](https://doi.org/10.1137/17M1111930); [accepted manuscript](https://ueaeprints.uea.ac.uk/id/eprint/67326/1/leaf_reconstructible_SIDMA.pdf).

Section 10 asks whether almost all networks on a fixed leaf set are leaf-reconstructible, and whether almost all have leaf-reconstruction number at most two. The paper proves almost-all results with fixed level and growing leaf set, a different regime. Its original reconstruction definition in Section 3 fixes the host vertex set. Raw suppression retains parallel edges. Our finite upper theorem allows other vertex counts; our one-card alternatives keep exactly the same vertex set.

**P. L. Erdős, L. van Iersel and M. Jones (2019), _Not all phylogenetic networks are leaf-reconstructible_, J. Math. Biol. 79, 1623–1638.** [DOI](https://doi.org/10.1007/s00285-019-01405-9); [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800874/).

This gives binary counterexamples for every leaf-set size at least four. It refutes a universal reconstruction conjecture and does not settle the proportion of reconstructible networks in the fixed-leaf-set, growing-reticulation ensemble.

**E. M. Luks (1982), _Isomorphism of Graphs of Bounded Valence Can Be Tested in Polynomial Time_, J. Comput. System Sci. 25, 42–65.** [DOI](https://doi.org/10.1016/0022-0000(82)90009-5); [author-hosted paper](https://ix.cs.uoregon.edu/~luks/iso.pdf).

This supplies the polynomial-time graph-isomorphism ingredient for testing the finite criterion on binary inputs. Rigidity can be tested by labelled individualization calls. Luks's algorithm is neither reimplemented nor formalized here; the checker uses exact finite backtracking.

## Classical inputs relevant only to the candidate asymptotic application

**B. Bollobás (1980), _A Probabilistic Proof of an Asymptotic Formula for the Number of Labelled Regular Graphs_, European J. Combin. 1, 311–316.** [DOI](https://doi.org/10.1016/S0195-6698(80)80030-8).

The candidate argument uses the standard cubic-configuration simplicity limit $e^{-2}$. This is not a premise of any finite reconstruction target.

**N. C. Wormald (1981), _The asymptotic connectivity of labelled regular graphs_, J. Combin. Theory B 31, 156–167.** [DOI](https://doi.org/10.1016/S0095-8956(81)80021-4).

The intended cubic-generator application uses asymptotic three-connectivity of uniform simple cubic graphs. This result alone does not identify the target uniform-network ensemble.

**B. D. McKay and N. C. Wormald (1984), _Automorphisms of random graphs with specified vertices_, Combinatorica 4, 325–338.** [DOI](https://doi.org/10.1007/BF02579144); [author-hosted scan](https://users.cecs.anu.edu.au/~bdm/papers/AutomSpecDeg.pdf).

The published title says “specified vertices”; it is reproduced exactly. Corollary 3.7 was read from the primary scan and independently inspected by a second agent. Its bounded-degree expected-automorphism conclusion is relevant to the degree sequence with a fixed number of degree-one vertices, no degree-two vertices, and all remaining degrees three. The candidate change-of-measure argument needs the **expected excess automorphism count**, not merely asymmetry with probability tending to one. The finite group-action identity is proved here; the literal network action/stabilizer identification remains outstanding.

## Searches and conclusion

Searches covered exact and variant phrases for “leaf-reconstruction number”, “almost all”, “fixed leaf set”, “random cubic”, “asymmetric”, and “two leaf cards”, alongside the original title, cited papers, author publication lists, and recent 2024–2026 reconstruction work. The final refreshed queries included:

```text
"leaf-reconstruction number" "almost all"
"phylogenetic networks" "reconstruction" "asymmetric" "two"
"leaf-reconstructibility" random networks 2024 2025 2026
```

The refreshed results again returned the 2018 question, the 2019 counterexamples, and unrelated rooted-network normalization/reconstruction work. No source located in this audit claims a resolution of the fixed-leaf-set almost-all question or this exact finite rigid-core criterion. The main PR should therefore say **no published resolution was located**, not that exhaustive novelty has been proved.

The present contribution is deliberately **Partial**: a finite certifier and a broad graph class, with exact counting tools for a proposed asymptotic continuation. None of the cited random-graph theorems is falsely presented as a new theorem, and the incomplete ensemble application is not advertised as settled by literature.
