# Verification and proof scope

The partial result gives exact full multiset Robinson–Foulds means and variances for two fixed network shapes with a uniform relative leaf permutation. The hardwired multiset counts every vertex and retains repeated clusters, as in Section 5 of Moulton, Oldman and Wu. Section 6 asks for analytical network-distance moments under generation laws and discusses sampling level-1 networks. The conditional formula supplies the RF moments given the shapes. The source's topology-changing generators, uniform topology laws and trinet distance moments remain open here. [Author manuscript](https://ueaeprints.uea.ac.uk/id/eprint/62948/1/Trinet_IPL_rev.pdf)

The independent review checked the restriction and reassembly of permutations on colour fibres, the threshold minimum identity, and the mean and variance expansion including ordered diagonal feature pairs. Root and leaf clusters stay in the multiset, and literal graph relabelling preserves the descendant-set interpretation. The triangle example has mean `8/3` and variance `32/9`. The equal-size multiset example isolates the dependence of the variance on the joint feature counts. [Manuscript](docs/paper.pdf)

## Proof coverage

| Paper | Lean source |
| --- | --- |
| Theorem 1, exact RF moments | `Main.lean`, `Moments.lean`, `Histograms.lean` |
| Lemma 2, actual graph relabelling | `Graph.lean` |
| Lemma 3, threshold multiset identity | `Threshold.lean` |
| Lemma 4, colour-fibre count | `Fibres.lean` |
| Lemma 5, histogram contraction and support bound | `Histograms.lean` |

The formal sample space is `Equiv.Perm α`. The permutation count is proved by restricting and reassembling bijections on actual colour fibres. Empty taxa/colour fibres are permitted in the algebra. The actual graph cluster uses reflexive-transitive edge reachability.

Lean uses the factorial coefficient. The manuscript proves the binomial rewriting used by the calculator and gives the implementation and word-operation analysis.

## Checks

The pinned Lean build and package-wide standard-axiom audit pass. Comparator accepts the scoped targets in Lean, NanoDa and verified Con-Ron. The extracted archive passes the standalone build, axiom audit, source synchronization, and exact permutation and graph checks. The package metadata validates against the official v0.4 schema.

The DFS graph oracle and direct permutation checker are independent of the reverse-topological cluster and histogram implementation. [Exact replay receipt](checks/results.json)
