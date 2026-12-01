# Every quartet median refines the strict consensus

**Claimed for `lafond2019.5`.** An input-unanimous split occurs in every optimum of Weighted Quartet Consensus. The full set of solutions is the product of the optimal binary refinements at the vertices of the strict consensus. The exact solver returns a tree, its unrestricted quartet score and the number of optimal labelled trees. Its running time is fixed-parameter tractable in the largest strict-consensus degree. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## Source and scope

The inputs are a nonempty profile of complete unrooted binary trees on the same labelled taxa, with repeats allowed. Lafond and Scornavacca's Section 7 asks for structural properties of consensus that can give practical exact algorithms. Section 6 uses numbers of ambiguous four-sets or discarded quartets as parameters. The present degree parameter can stay four while the input ties on **Θ(n⁴)** four-sets. [Conference paper](https://doi.org/10.4230/LIPIcs.CPM.2017.28) · [Journal paper](https://doi.org/10.1016/j.tcs.2018.10.005)

Bryant and Steel and the ASTRAL authors supplied the local quartet dynamic program. The new mathematical contributions claimed here are a projection showing every optimal tree preserves every unanimous split, the exact factorization of all optima, and compression of each local instance by incident-branch sizes. For a star consensus this specializes to the unrestricted exponential search. Literature searches for quartet medians, common-split preservation, strict-consensus refinement and the ASTRAL recurrence located the published local algorithms. A search of open and closed PRs for this row returned no previous contribution. The ASTRAL ratio paper (#267) studies the search restricted to input splits, and #197 studies split-constrained optimization. [Bryant–Steel](https://doi.org/10.1006/jagm.2000.1133) · [ASTRAL-II, Section 2.1](https://doi.org/10.1093/bioinformatics/btv234) · [PR 267](https://github.com/vltanh/phylogenetics-open-questions/pull/267) · [PR 197](https://github.com/vltanh/phylogenetics-open-questions/pull/197)

## Running the solver

Input is a JSON array of binary trees with common leaves numbered 0 through n−1. The outermost pair marks a presentation root on an arbitrary edge. Child order has no significance. This example has two optimal trees, each with quartet score one.

```sh
echo '[[[0,1],[2,3]],[[0,2],[1,3]]]' | python3 checks/solver.py
python3 checks/check.py
```

The test compares score, topology and optimum count with exhaustive unrestricted enumeration on 924 profiles (19 on four taxa, 815 on five, 75 on six and 15 on seven). The 63-taxon test gives 2,097,152 optimal trees on a strict consensus of degree four. Its output count follows from 21 independent three-leaf attachments, each with two winning choices. The reference solver uses integer arithmetic and the standard Python library. A population-scale benchmark remains outside these checks.

## Lean source bridge and verification

The [definitions](lean/QuartetComponents/Defs.lean) represent unrooted binary trees by all quartet resolutions witnessed by a complete rooted binary presentation. Suppressing its artificial root produces the unrooted tree, and subdividing any edge gives a presentation in the other direction. A split is present precisely when all its two-by-two quartets group the corresponding two pairs (Theorem 1). The complete quartet code determines every split by this test, hence the labelled topology. The library uses the same quartet presentation as the project package for the all-orders dominance question. [Source revision](https://github.com/vltanh/phylogenetics-open-questions/blob/c2114a9c8d644cfeef6a02343479c25769a5335a/answers/packages/lafond2019.1-extension/lean/QuartetDominance/Defs.lean)

With an outgroup, common nonempty split sides excluding that taxon give the consensus clusters. Every nonsingleton such cluster identifies an internal vertex. Its maximal proper children and its complement are precisely the incident branches. A four-set contributes to that vertex when its four leaves have distinct branches. The Lean definitions compute local scores on the original leaves. In the solver, replacing each such quartet by its port representatives and multiplying by the product of branch sizes sums the same integer weights (Theorem 2).

The [seven draft targets](lean/QuartetComponents/Results.lean) state the exact score gain, all-optima split condition, score decomposition, global optimality criterion, product count, double-score identity and subset recurrence. Theorem 3's machine running time and traceback are in the manuscript. All seven library proofs remain unfinished. The Challenge has seven intentional placeholders and the Solution references the library. The four-page PDF build, finite enumeration, Palomar v0.4 schema, static Lean-source inspection and shared-definition checks ran. Lean compilation, the kernel audit, Comparator and registry preflight were deferred. [Standalone Palomar archive](palomar-source.tar.gz) · [Archive SHA-256](SHA256SUMS)

The-Anh Vu-Le directed the project research. OpenAI Codex prepared the manuscript, software and Lean draft. A second Codex agent examined the projection, four-set partition and double-count argument. Human mathematical and statement review remain pending.
