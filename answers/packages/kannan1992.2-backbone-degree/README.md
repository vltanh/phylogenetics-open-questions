# Perfect phylogeny with a bounded-degree binary backbone

**Partial for kannan1992.2 and its duplicate kannan1994.1.** Given complete, unordered character states, the binary columns either already conflict or force a backbone tree. If its internal vertices have degrees \(d_v\), the paper constructs a perfect binary topology, or rejects the matrix, in \(O(n^2k+\sum_v3^{d_v})\) operations. The same number of arithmetic operations counts every labelled binary topology, irrespective of ancestral labels. Arbitrarily many columns may have five or more states. The Kannan–Warnow running-time target holds when the maximum backbone degree is at most the alphabet size. A backbone that is a star may still require exponential work in this algorithm.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python implementation](checks/backbone.py) and [finite verification](checks/verify.py)
- [Lean declarations](lean/BackboneDegree/Results.lean), [source definitions](lean/BackboneDegree/Defs.lean) and [Palomar configuration](lean/palomar/BackboneDegree/formalization.yaml)

## Sources and prior work

Kannan and Warnow pose the same fixed-state time and technique conjecture in the final paragraph of their 1992 paper and in the 1994 analysis. The 1994 four-state method splits on the interactions of a base character. Their later proper-cluster dynamic program uses \(O(4^r nk^2)\) operations on arbitrary complete matrices. The new algorithm handles many-character matrices whose binary data limit the unresolved degrees. It leaves the unrestricted time conjecture and the proposed extension of the four-state method open. [1992, p. 258](https://doi.org/10.1137/0405019) · [1994, Theorem 5.4 and §5.6, pp. 735–736](https://doi.org/10.1137/S0097539791222171) · [Agarwala and Fernández-Baca, 1994](https://doi.org/10.1137/S0097539793244587) · [1997, Definition 2.2 and §4.4, pp. 1750, 1756](https://doi.org/10.1137/S0097539794279067)

Steel lists a related optimal parsimony refinement question for a supplied tree. Wu, Moulton and Steel's Theorem 1.1 optimizes the score with parameter dependence on the number of characters. Here the target is the zero-homoplasy case with arbitrarily many characters and a backbone extracted from the input. A catalogue and all-state PR search found no earlier package for the exact Kannan–Warnow question. PR 626 concerns incompatible subfamily sizes. [Steel, PC4, p. 4](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf) · [Wu, Moulton and Steel](https://doi.org/10.1109/TCBB.2008.100) · [Related PR 626](https://github.com/vltanh/phylogenetics-open-questions/pull/626)

## Reproduction

Run from this directory. Input columns contain one state per taxon, numbered from zero. In a returned nested pair, the omitted taxon 0 attaches above the root. A null tree accompanies a zero count.

```sh
python3 -B checks/verify.py
echo '{"n": 5, "columns": [[0,0,1,1,1]]}' | python3 -B checks/backbone.py
tectonic -X compile docs/paper.tex
```

The finite verifier compared all unordered pairs of set partitions for 4, 5 and 6 taxa and 320 seeded profiles on 7 taxa against Fitch scores on *every* binary topology. Both counts and returned witnesses passed. The 22,524 profiles include incompatible inputs. A separate seven-taxon check verified two local factors and repeated columns. The PDF built with Tectonic. Metadata loading, Lean source-layout inspection and a textual comparison of all eight Challenge/Solution signatures ran. No Lean compilation, kernel audit, Comparator, or registry preflight ran.

## Formal source bridge

| Mathematical object or claim | Draft representation |
|---|---|
| Leaf-labelled unrooted binary topology | A named outgroup plus a rooted binary shape covering the other taxa exactly once. Child order is canonical by least taxon. |
| Convex state extension | A state assignment to all vertices agreeing with the leaves, with one fewer change than the number of occupied states. On a tree, deleting changing edges leaves one region per state exactly at that threshold. The vertex inserted on the outgroup edge can copy an endpoint state. |
| Backbone and local ports | The laminar clusters of all two-state columns, the outgroup complement and singleton clusters. The children of a cluster form its descendant ports. Its parent port is implicit. Unions of child blocks lift local cuts to taxon splits. |
| Independent refinement | A cardinality product and an assembly theorem joining a choice of local trees. The count ranges over binary topologies and can exceed the number of minimal phylogenies. |
| Quartet compression and recurrence | Representative pairs detect the splitting of port groups. Each fork decomposes by the child containing a chosen taxon. |
| Running time | Numeric bounds on the subset/submask work and degree-alphabet corollary. Source-level complexity accounting and the link to the Python program are given in the paper. |

All eight results in the Lean library currently end in `sorry`. The eight Challenge placeholders are intentional. The Solution forwards to the draft library. The program's running time and agreement with the definitions have no machine-checked proof. The included audit is intended for use after the outstanding proofs and compilation.

OpenAI Codex developed the manuscript, executable, Lean draft and checks for the Formal Phylogenetics project. Mathematical credit for the conjecture, the four-state algorithm and earlier fixed-state algorithms belongs to their original authors. The package has received no independent mathematical or Lean review.
