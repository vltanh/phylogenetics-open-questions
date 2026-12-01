# Arbitrary clique minors in temporal tree-child galled networks

Question [`teo2025.2`](https://doi.org/10.1098/rstb.2023.0310) asks about the treewidth of galled phylogenetic networks after moralization. This package gives an explicit answer to the boundedness question:

> For every `n > 0`, a finite rooted binary network can be simultaneously **galled, temporal and tree-child**, have a leaf as every reticulation's only child, and contain a **K_n minor** in both its underlying undirected graph and its moral graph.

All leaves can have one common time in the temporal assignment. No reticulation is an ancestor of another. The standard graph-theoretic consequence is treewidth at least `n − 1`, so these restrictions do not provide a constant width bound for exact junction-tree calculations.

## Contribution and prior work

Coronado, Pons and Riera already proved arbitrary clique minors for **tree-child** networks in [Proposition 7 of their 2024 paper](https://doi.org/10.1007/s11538-024-01374-1). Their construction chains reticulations within a blob. The contribution here is the simultaneous **galled, temporal and leaf-child restrictions**, including the absence of reticulation ancestry. Galled networks are broader than galled trees (level-1 networks); overlapping galls are permitted.

The witness has `n²` reticulations, `3n² + 1` leaves and `8n² + 1` vertices. No optimality of these counts is claimed. The result gives a structural obstruction to a constant-width guarantee; it does **not** prove hardness of any particular likelihood model or rule out practical exact inference on many galled networks.

## The construction

A caterpillar backbone has a side port for each ordered incidence `(i,j,b)`, where `0 ≤ i,j < n` and `b` is 0 or 1. Every port has a pendant leaf. Reticulation `h_ij` has parents `p_ij^0` and `p_ji^1` and has a single leaf child.

For branch set `B_i`, take the consecutive backbone segment with first index `i`, all its ports, and all reticulations `h_ij`. Each branch is connected, the branches are disjoint, and the edge from `p_ji^1` to `h_ij` joins every pair of distinct branches. This is a complete-minor certificate before moralization. Keeping all underlying edges after moralization preserves it.

The port leaves ensure tree-childness. Giving backbone vertices increasing times, all ports and reticulations one common later time, and their leaves a still later time proves temporality. The tree-only backbone joins each hybrid's two parents, proving galledness.

## Formal scope

The Lean development proves all numbered results of [the paper](docs/paper.pdf), from the explicit finite vertex type and arc relation. It checks acyclicity, root reachability, every degree condition, the time assignment, galledness, branch connectivity, disjointness and pairwise touching. Network-class membership is proved, never assumed.

The standard implication “a K_n minor forces treewidth at least n − 1” is cited separately in the paper. Tree decompositions and the proof of minor-monotonicity of treewidth are outside the formalization. The formal result is the full constructive minor certificate that supplies its hypothesis.

| Paper result | Lean declaration |
|---|---|
| Lemma 1: binary network and additional restrictions | `binary_network`, `tree_child`, `temporal`, `contemporaneous_temporal`, `galled`, `hybrid_children_are_leaves` |
| Lemma 2: clique minors | `underlyingCliqueMinor`, `moralCliqueMinor` |
| Theorem 3: unrestricted family | `arbitrary_clique_minors` |
| Lemma 4: no reticulation ancestry | `no_hybrid_ancestor` |
| Size formulas in Section 4 | `vertex_count`, `hybrid_count`, `leaf_count` |

## Reproduce

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/GalledMinors/comparator.json
cd ..
python3 checks/verify.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The independent Python check validates every graph property and all branch certificates for `1 ≤ n ≤ 12`; the Lean theorem applies to every positive integer. Only the independent Challenge contains proof placeholders. The Solution imports the proof library and supplies the exact challenge statements.

### Verification performed

The pinned Lean compiler checked every proof module, the independent Challenge and the Solution. The axiom audit reports only `propext`, `Classical.choice` and `Quot.sound` for all audited results; no solution theorem depends on `sorryAx` or a custom axiom. Definition synchronization and the independent Python checks passed.

The Palomar comparator accepted its configuration and dependencies, then its isolated Challenge build was blocked by the host sandbox: `bwrap: NETLINK_ROUTE socket: Operation not permitted`. Consequently the separate comparator and Nanoda checks have not run. The package is prepared for submission, with that environment validation step still outstanding; the native Lean checks above succeeded.

## Layout

- `docs/paper.tex`, `docs/paper.pdf`: coherent draft and source, with motivation, prior work and full proof.
- `lean/GalledMinors/Defs.lean`: independent definitions and explicit construction.
- `lean/GalledMinors/Local.lean`: local degrees and acyclicity.
- `lean/GalledMinors/Network.lean`: root reachability, network-class certificates, tree paths and ancestry.
- `lean/GalledMinors/Minors.lean`: explicit branch sets and the main theorem.
- `lean/GalledMinors/Counts.lean`: exact vertex, reticulation and leaf counts.
- `lean/palomar/GalledMinors/`: Challenge, Solution, comparator configuration and registry metadata.
- `lean/scripts/`: definition synchronization and axiom audit.
- `checks/verify.py`: supplementary independent checks.

Palomar project path: `teo2025.2-galled-network-minors/lean`. The files form a prepared submission package; no external submission is claimed.

## Provenance

The-Anh Vu-Le directed the work. OpenAI Codex researched the sources and developed the construction, paper, Lean code and checks. This is an AI-assisted research draft; no endorsement by the cited authors or human line-by-line review is claimed. License: Apache-2.0, inherited from the repository.
