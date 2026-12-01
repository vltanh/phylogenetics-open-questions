# Minimum tree covers of binary phylogenetic networks

**Claimed for `semple2018.1`.** The number of embeddings of phylogenetic trees on all taxa needed to cover every arc is the maximum of the minimum cover sizes of the bridge components. A local inclusion–exclusion formula computes the exact positive minimum for every finite rooted binary input. At level $r$, computing the value takes $4^r$ times a polynomial in $r+1$ times the network size. A constructive algorithm uses $8^r$ in the corresponding bound. A single-destination piece of any level has a polynomial matching algorithm and an antichain certificate for its value. The universal upper bound of $r+1$ is attained for each $r$. See the [paper](docs/paper.pdf) and [TeX source](docs/paper.tex).

## Source and published results

Semple and Simpson specify a simple rooted binary DAG, with tree embeddings on the full leaf set, retaining the root and allowing a unary root stem. The covering uses at most $k$ embeddings and $k$ is positive. Section 2 poses the general problem immediately after Theorem 2.4. Their Theorem 2.1 characterizes two-tree coverability by the absence of adjacent reticulations. Theorem 2.4 gives the minimum from stack source arcs when every sink is visible. Their Figure 2(i) and (ii) give examples with minima five and four. [Original article](https://doi.org/10.1007/s11538-018-0463-x) · [Author PDF, pp. 3, 6–7](https://www.math.canterbury.ac.nz/~c.semple/papers/SS18.pdf)

Jack Simpson's thesis revisits this joint work in Chapter 6. The general instance in §6.1, Proposition 6.3.2 and Theorem 6.5.8 concern the same arc-cover model. The theorem in §6.5 applies to the sink-visible class. Davidov et al. instead optimize the vertex count of a single covering subtree. Their minimum-cost flow algorithm therefore answers a different optimization problem. [Simpson, Chapter 6](https://hdl.handle.net/10092/17399) · [Davidov et al., problem definition and main algorithm](https://arxiv.org/abs/2009.12413)

Björklund, Husfeldt and Koivisto's Lemma 3 and Theorem 1 in §3.1 count ordered covers with repetition for a supplied set system. Dilworth's theorem identifies chain-partition number and maximum antichain size in a finite poset. The new arguments identify the network set system using pruned local switchings, prove its composition across bridges, give a sharp level bound and identify the arc poset when a piece has one destination. The unrestricted polynomial-time complexity remains open here. [Set-cover identity](https://doi.org/10.1137/070683933) · [Dilworth's theorem](https://doi.org/10.2307/1969503)

The December 1, 2026 search covered the source paper and author PDF, the titles of its 11 OpenAlex-indexed citing works, candidate primary sources, the repository question and draft tables and the titles, bodies and branch names of all open and closed PRs through #677. Searches included the source title, question ID, sink visibility, tree-coverability and embedding-based arc covering. No earlier direct resolution, duplicate catalogue question or independent open-problem collection repeating this particular problem was identified.

## Solver and checks

The Python solver returns the optimum and the individual embeddings as arc lists. The input lists distinct vertex identifiers and directed arcs, using the sink vertex identifiers as taxon labels.

```sh
python -m pip install -r checks/requirements.txt
python checks/cover.py <<'JSON'
{"vertices":["r","a","b"],"arcs":[["r","a"],["r","b"]]}
JSON
python checks/verify.py
```

The general solver uses breadth-first search on unions of pruned masks. Its default uses maximum matching for pieces with one destination. To use the level-parameterized algorithm on every piece, call `minimum_cover(graph, use_matching=False)`. The independent raw-subset oracle enumerates candidate arc subsets and tests arborescence, full leaf set and full union directly.

Checks run on the submitted sources included both Figure 2 examples, 50 small generated networks checked against the raw-subset oracle, 80 larger generated networks, the singleton and six sharp examples. All their returned embeddings and unions were inspected by the verifier and their sizes cross-checked against local inclusion–exclusion counts. Matching and counting agreed on up to three layers of the one-taxon construction. An additional level-121 instance returned four valid covering embeddings. The first layer is an independent four-arc lower bound. The TeX source was compiled twice and its three-page PDF was inspected for the theorem statements and references.

## Lean and Palomar

[Definitions](lean/TreeCover/Defs.lean) use a topological numbering of vertices. Finiteness and acyclicity give such a numbering for every source network. Original leaves serve as distinct taxon labels. In each bridge component, marks are the leaves and tails of outgoing bridges. A trimmed arborescence connects its entry to all marks, and every included arc extends to a mark. This permits a marked internal vertex. The `Cover` predicate pads a nonempty family by repetitions; the vacuous single-vertex network has optimum one. The ternary tree, reticulation and leaf degree cases, unique root, bridge deletion, actual reachability, surviving mask and acyclic arc order all appear in the definitions.

The [library draft](lean/TreeCover/Main.lean) has five unfinished proofs: `glue`, `levelBound`, `levelSharp`, `countCriterion` and `oneTerminalWidth`. The [Challenge and Solution](lean/palomar/TreeCover/) have matching signatures. Five additional Challenge holes are intentional. The implementation complexity and the worked examples are manuscript results. The archive [submission.zip](submission.zip) opens as a standalone source package; the Lake project is under `lean/`. The pinned manifest matches the reference question package.

Static checks read the formalization metadata with the Palomar registry metadata loader, verified that the four Lean source files meet its source-layout policy, and compared all five target signatures and the copied Challenge definitions. No Lean compilation, theorem proof check, comparator run or Palomar registration was performed. For future verification, run `lake build` inside `lean/` after completing the five proofs.

The question and its cited special cases are due to Charles Semple and Jack Simpson. The Formal Phylogenetics project supplied the catalogue and packaging format. OpenAI Codex prepared the extension, manuscript, Lean statements, software and computational checks under the repository maintainer's research direction. Independent mathematical review is pending.
