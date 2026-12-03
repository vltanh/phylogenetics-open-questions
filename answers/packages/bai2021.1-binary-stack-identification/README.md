# Binary ancestral profiles determine the stack identification

**Question** [bai2021.1](../../../questions/bai2021.1.json)

The unrestricted conjecture is false by a published example. In the binary case the draft proves that the two stack identifications are isomorphic whenever one of the two networks is orchard and their ancestral profiles agree. The binary rival may be nonorchard.

[Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Standalone Palomar source](submission/palomar-source.zip)

## Published counterexample and exact source scope

Bai, Erdős, Semple and Steel use rooted DAGs without parallel arcs, with tree out-degree two and unrestricted reticulation in-degree. Theorem 3.2 assumes both networks are orchard. Section 5 asks whether the rival can be unrestricted and explicitly mentions the binary case. The conclusion concerns stack identifications. It differs from asking whether the rival itself must be orchard. [Original article](https://doi.org/10.1016/j.mbs.2021.108537) · [Author PDF, §§3–5](https://www.math.canterbury.ac.nz/~c.semple/papers/BESS20.pdf)

Reichling, van Iersel and Murakami, *Advances in Applied Mathematics* 172 (2026), article 102953, Fig. 1 on p. 2, give a binary stack-free source and a semi-binary stack-free rival. Their p. 3 discussion and Fig. 2 certify that the binary source is orchard. The full μ-multiset agrees, so the ancestral profiles agree after deleting one copy of each leaf unit vector. The source has three reticulations of in-degree two and the rival has two of in-degree three. Each stack identification is the original network because neither contains an arc between reticulations. The nonisomorphic pair therefore gives a published negative answer to the unrestricted question. It also contradicts the unrestricted competitor wording in the earlier paper's Theorem 3.1. [Published paper and figures](https://doi.org/10.1016/j.aam.2025.102953) · [Final PDF](https://pure.tudelft.nl/ws/portalfiles/portal/253763142/1-s2.0-S0196885825001150-main.pdf#page=3)

The same paper's Fig. 7, p. 13, gives a two-leaf binary orchard and a binary nonorchard rival with the same ancestral profile. Both have a stack. Their collapses agree directly. The new theorem handles every binary pair. Its final step uses the paper's Theorem 1, the result for in-degree-augmented profiles of stack-free semi-binary networks. Bai's 2023 thesis treats orchard obstructions by linked sets in Ch. 3 and discusses a bow-free reconstruction statement in Ch. 6. The graph reductions and the published in-degree-augmented theorem suffice for the binary proof here. Searches of all open and closed PRs by stable ID and ancestral-profile terms found the existing restricted literature record and no dedicated resolution for this question. [Thesis](https://ir.canterbury.ac.nz/server/api/core/bitstreams/8859d449-5be1-4dcc-b77c-5001f5cd9b3d/content)

## Construction and checks

An orchard branching profile cannot equal twice another vector. Follow a reduction sequence until one of two relevant branching vertices disappears. Its surviving partner would have only one supported leaf. This rules out parallel arcs in the binary rival's stack identification. Profile multiplicities then give the in-degrees after collapsing the stacks. A class of multiplicity `g > 1` gives a reticulation of in-degree `g` and its terminal of in-degree one. Singleton classes contribute their terminal; the root has in-degree zero.

Run `python checks/augment.py profile.json` with a labeled-leaf count under `leaves` and nonleaf integer path vectors under `profile`. The input must be known to be realizable by a binary orchard network. The program computes the in-degree-augmented profile of its stack identification. Run `python checks/verify.py` to reproduce the two published figures by their edge lists and check the transformation on 600 binary orchard sources and 353 paired profile-preserving swaps. Among the swaps, 247 rivals were nonorchard.

The three Lean targets are the branching-vector lemma, the augmented-profile construction and the binary collapse theorem. The final theorem names the published in-degree-augmented encoding theorem as a hypothesis. All three proof bodies are unfinished. Lean elaboration, kernel verification and Comparator are deferred. The archive pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Bai, Erdős, Semple and Steel posed the question. Reichling, van Iersel and Murakami supplied the published counterexamples and in-degree-augmented theorem. The-Anh Vu-Le directed the research. OpenAI Codex developed the binary collapse theorem and prepared its manuscript, checks and Lean drafts.
