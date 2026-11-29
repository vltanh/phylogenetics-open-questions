# Common displayed trees of level-one networks

**Question:** `docker2019.1` — Döcker, Linz, and Semple (2019), Section 5.

**Mathematical draft claim:** Common-Tree-Containment is polynomial-time solvable for rooted binary level-one networks. The algorithm handles any finite number of input networks on the same taxon set. Each rooted-triple restriction depends on at most one gall switch; equality of the restrictions reduces to signed Boolean parity equations.

**Verification:** manually reviewed Lean draft, **not compiled**. The seven Palomar Challenge/Solution statements are text-identical. Proved files contain no `sorry`, `admit`, or extra axioms. No elaboration, kernel, Comparator, or NanoDa acceptance is claimed.

## Result and strongest supported scope

The proof uses actual recursively substituted binary trees. At a block containing all three queried taxa in one child, every other child restricts to empty and both local frames suppress to that child. At the first block separating them, each child has at most two query taxa, hence a fixed restriction. Only that block's switch can affect the triple. This covers arbitrary nested galls, empty gall sides, triangle galls, and unary-root suppression.

Comparing each input to a reference network gives parity constraints. A consistent signed component has one free Boolean choice; the component containing the constant vertex is fixed. A contradiction produces an odd closed walk as a no-certificate. A satisfying assignment produces the common displayed tree directly.

The Python reference solver additionally counts distinct common trees and minimizes arbitrary rational incoming-arc switching costs. Both consequences have componentwise hand proofs in the paper and exact finite implementation checks. **Their complete component parametrization and runtime analysis are outside the present Lean scope.**

The supported graph class is the source problem's rooted binary level-one class. The more general formal core accepts two-frame substitution blocks with disjoint child taxa. Different graphs use disjoint switch names. Output trees are compared up to label-preserving isomorphism, not ordered child syntax.

## Files

- `docs/paper.tex` / `docs/paper.pdf`: draft paper, including proof and exact formalization boundaries.
- `lean/CommonLevelOne/Defs.lean`: actual binary trees, substitution blocks, finite restriction algebra, compiler, and parity definitions.
- `lean/CommonLevelOne/Main.lean`: no-hole proof drafts.
- `lean/palomar/CommonLevelOne/`: independent Challenge, matching Solution, Comparator configuration, and v0.4 metadata.
- `checks/common_tree.py`: actual-graph solver, with validation, gall decomposition, LCA compiler, parity solving, counts, and weighted optimization.
- `checks/verify.py`: independent direct graph-switching enumeration.
- `RESEARCH.md`: source audit, priority choice, and remaining work.

## Paper–Lean map

| Paper | Lean library declaration | Palomar target |
|---|---|---|
| Lemma 1, actual-tree semantics | `Network.eval_realize` | `eval_realize` |
| Lemma 1, disjoint query supports | `Network.queryValid_of_valid` | `queryValid_of_valid` |
| Lemma 2, first separating block | `Network.compile_correct` | `compile_correct` |
| Lemma 3, exact comparison | `checks_iff` | `checks_iff` |
| Theorem 4, arbitrary-family reduction | `common_triples_iff` | `common_triples_iff` |
| Theorem 5, observable switches | `Expr.same_readout_iff` | `same_readout_iff` |
| Lemma 6, negative certificates | `signedWalk_sound`, `odd_closed_walk_obstruction` | `odd_closed_walk_obstruction` |

All library names are in `CommonLevelOne`; Palomar names are in `CommonLevelOneChallenge`.

The following are explicit background / engineering boundaries: conversion from a raw graph to its recursive gall expression, the classical theorem that complete rooted triples determine the labelled rooted tree, fast LCA implementation, graph-component enumeration, and machine runtime. They are not assumed as a unary-dependency promise in the main proof: locality itself is proved from tree substitution and disjoint taxon sets.

## Executable use

```sh
python3 checks/common_tree.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/check_statements.py
```

Input is JSON with a `networks` list. Each entry supplies `root`, an `edges` list of ordered vertex pairs, and a `leaves` object mapping graph vertices to taxon labels. Optional `switch_costs` map a reticulation vertex to `[cost0, cost1]`; parent order is lexicographic. Costs can be exact rational strings and may be signed. All inputs must have the same distinct taxon set. One- and two-taxon cases are supported.

For total graph/frame size `B`, `m` networks, and `n` taxa, the binary-lifting implementation uses `O((B + m choose(n,3)) log(B+2))` time and `O(B log(B+2) + m choose(n,3))` space. This is a reference implementation, not extracted verified code.

## Checks performed

- 160 generated actual graphs on 1–8 taxa.
- 560 one-, two-, or three-network intersection instances.
- 136,729 comparisons of direct graph-switching restrictions, the recursive proof interpreter, and the fast LCA compiler.
- Exact agreement on feasibility, distinct common-tree count, signed rational switch-cost minimum, and odd closed-walk certificates.
- Seven byte-normalized Challenge/Solution statement comparisons; no proved-source placeholders.

These checks are finite implementation checks. They do not certify Lean elaboration or replace the general proof.

## Deferred Lean verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CommonLevelOne/comparator.json
```

These commands are supplied for a later verification pass and were **not run** for this draft. The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Palomar project path: `docker2019.1-common-level-one-trees/lean`. The package is prepared for submission; no submission or acceptance is claimed.

## Sources and status

The source question is [Döcker–Linz–Semple 2019](https://doi.org/10.1016/j.tcs.2019.09.003). Their [2024 hypercube/display-set paper](https://arxiv.org/abs/2211.06549) is related prior work and is credited; it reconstructs from an explicitly supplied tree collection rather than intersecting network representations. The classical rooted-triple encoding background is credited in the manuscript.

This is a claimed mathematical resolution of the binary level-one decision problem, with an uncompiled formal draft and the precise formal boundaries above. Higher-level networks, nonbinary networks, missing taxa, approximate agreement, and arbitrary topology-dependent objectives remain outside scope. Specialist review, novelty review, Lean compilation, and raw-graph formalization remain pending.

License: Apache-2.0. The-Anh Vu-Le directed the research; OpenAI Codex (GPT-6 Astra Pro) prepared the proof, draft, and implementation.
