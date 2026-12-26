# Bounds on the split nodal diameter of tree-child time-consistent networks

Let $D_n$ be the diameter in [cardona2009-metrics2.1](../../../questions/cardona2009-metrics2.1.json), with $n\ge3$ and $m=n-1$. The draft proves

$$
\frac{2(m^3-m)}{3}-2(m-1)+\left\lfloor\frac{m^2}{2}\right\rfloor
\le D_n\le
(n-1)\left(n(2n-4)-\left\lfloor\frac{(n-1)^2}{4}\right\rfloor\right).
$$

The lower bound comes from two binary networks and is the exact diameter of their fixed-leaf family. The upper bound applies to the source's full class, including nonbinary tree vertices and hybrids. The bounds give cubic order for both classes. The exact full-class diameter and its leading coefficient remain open. [Original question and metric, §4, pp. 459–460](https://doi.org/10.1109/TCBB.2008.127)

The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) derives an individual depth bound from the source's three one-leaf expansions. It then bounds each distance row by the larger of the two depths for its label. For the lower bound, repeated hybrid expansions with two parents give two directed lineages. Reversing the labels on one lineage while holding a distinguished leaf fixed attains the family diameter.

We also tested the source's size-extremal network that uses all old leaves as parents at every hybrid expansion. For four taxa its diameter over all leaf relabellings is 14, below the full-class diameter 20. This family's attainment of the largest height does not identify general diameter extremizers. A natural approach using the individual longest root-to-leaf lengths alone leaves a gap between the cubic coefficients $2/3$ and $7/4$. [Source family, §3, p. 458](https://doi.org/10.1109/TCBB.2008.127)

The [Python check](checks/verify.py) constructs the explicit binary graph, verifies the temporal constraints and computes its split lengths from the directed paths. For each size through nine leaves it tests every order of the labels other than the fixed leaf. It also generates all labelled three- and four-leaf TCTC networks by the source expansions and reproduces their published diameters, 6 and 20. [Output](checks/results.json)

## Lean and Palomar

[Draft.lean](lean/NetworkNodalBounds/Draft.lean) defines the full network class, path lengths, the metric and the explicit binary construction. It represents the source's times by naturals, which suffice because translating any finite integer assignment leaves all comparisons unchanged. Five proof obligations are unfinished. The upper-bound proof includes the step that uses the source's one-leaf expansion theorem.

The [standalone Palomar source archive](palomar-source.tar.gz) contains the [Challenge](lean/palomar/NetworkNodalBounds/Challenge.lean), [Solution](lean/palomar/NetworkNodalBounds/Solution.lean), [Comparator](lean/palomar/NetworkNodalBounds/comparator.json), [metadata](lean/palomar/NetworkNodalBounds/formalization.yaml), and the pinned Lake project. Lean compilation, kernel verification and Comparator execution are deferred.

Gabriel Cardona, Mercè Llabrés, Francesc Rosselló, and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof and prepared the draft, executable check and Lean source.
