# Binary ancestral profiles determine the stack identification

**Question** [bai2021.1](../../../questions/bai2021.1.json)

If two binary phylogenetic networks have the same ancestral profile and one is orchard, the manuscript proves that their stack identifications are phylogenetic networks and are isomorphic. The second network may be nonorchard. The [manuscript](docs/paper.pdf), [TeX source](docs/paper.tex) and [standalone Lean package](submission/palomar-source.zip) accompany the result.

## Published examples

Bai, Erdős, Semple and Steel use rooted acyclic graphs with branching out-degree two and reticulation in-degree at least two. Theorem 3.2 assumes both networks are orchard. Section 5 asks whether the rival can be arbitrary and includes the case of binary networks. [Bai et al., Theorem 3.2 and Section 5](https://doi.org/10.1016/j.mbs.2021.108537)

Figure 1 of Reichling, van Iersel and Murakami gives a binary stack-free orchard and a semi-binary stack-free rival. Their full leaf-path multisets agree, so deleting one unit vector per leaf gives the same ancestral profiles. The rival has reticulations of in-degree three and the networks have different reticulation counts. Each stack identification is the original graph. This refutes the unrestricted conclusion. Their Figure 7 shows that a binary orchard and a binary nonorchard rival can share an ancestral profile. Both have a stack and their identifications agree directly. [Reichling et al., Figures 1, 2 and 7](https://doi.org/10.1016/j.aam.2025.102953)

## Profile construction

An orchard branching vertex has positive path counts to distinct leaves. Its profile cannot equal twice another path vector. Following a reduction sequence to the removal of a branching vertex would leave the surviving branching vertex with only one reachable leaf. This excludes parallel arcs when identifying stacks in the binary rival. A vector of multiplicity `g > 1` contributes a vertex of in-degree `g` and a terminal vertex of in-degree one to the augmented profile. A singleton contributes its terminal vertex, of in-degree zero at the root and one elsewhere. Reichling et al., Theorem 1, identifies the two stack-free quotients from their common in-degree-augmented profiles. [Manuscript, Lemma 1 and Theorem 2](docs/paper.pdf)

Run `python checks/augment.py profile.json` with the number of leaves under `leaves` and nonleaf integer path vectors under `profile`. The input must be realizable by a binary orchard network. The program computes the in-degree-augmented profile of its stack identification. Run `python checks/verify.py` to reproduce the published figures from their edges and test the transformation on generated binary orchard networks and profile-preserving rivals.

## Lean scope

The checked declarations establish the binary degree identity, equality of reticulation counts from equal full profiles, and preservation of the augmented-profile isomorphism across the collapse representations. The transport theorem takes the published `ReichlingEncoding` as a hypothesis. It also takes valid stack-free quotient realizations with equal augmented profiles and orchardness of the source quotient. The branching-vector lemma, construction of the quotient, and calculation of its augmented profile are manuscript results. `BinaryStack.OpenGoals` states these proof obligations and the full binary theorem.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The archive pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The configured Comparator compares the scoped Challenge and Solution.
