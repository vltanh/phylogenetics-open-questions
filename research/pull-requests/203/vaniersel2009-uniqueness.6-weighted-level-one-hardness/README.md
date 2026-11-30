# APX-completeness of level-one triplet consistency

**Question:** `vaniersel2009-uniqueness.6`, the 2009 request to extend APX-completeness of MaxCL-0 to positive levels.

**Primary result:** the original **distinct, unweighted triplet-set** problem MaxCL-1 is APX-complete. A loopless digraph with `m` arcs gives exactly `9m` distinct triplets and

`OPT_network = 8 m + OPT_MAS`.

Every competing level-one network can be decoded to a strict source ordering without increasing additive loss. The L-reduction constants are **(17,1)**. An optimum uses one gall, with the private bottom taxa in a shared binary subtree. On the image family, **17/18** approximation is attainable and improving it is Unique Games-hard. From maximum-total-degree-three MAS instances, **all but two taxa occur in at most nine observations**.

This strengthens the earlier weighted-only draft in PR203. The directory keeps its existing name and old weighted modules for continuity; the primary paper and Palomar targets now establish distinct-unweighted hardness. Weighted hardness follows because unit-weight inputs are a special case.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Unweighted definitions](lean/TripletHardness/UnweightedDefs.lean), [set and synchronization proof](lean/TripletHardness/UnweightedBridge.lean), [occurrence formulas](lean/TripletHardness/UnweightedOccurrences.lean), and [main theorems](lean/TripletHardness/UnweightedMain.lean).
- [Standalone Challenge](lean/palomar/TripletHardness/Challenge.lean), [Solution](lean/palomar/TripletHardness/Solution.lean), [Comparator configuration](lean/palomar/TripletHardness/comparator.json), and [formalization metadata](lean/palomar/TripletHardness/formalization.yaml).
- [Independent unweighted DAG checks](checks/unweighted_dag_audit.py), with [saved results](checks/unweighted_dag_audit.json).
- [Runnable unweighted construction](checks/unweighted_reduction.py), with [example input](checks/example-unweighted-input.json) and [checked output](checks/example-unweighted-output.json).
- [Review record](docs/review.md), [source notes](docs/sources.md), and [submission archive](palomar-submission.zip).

## Nine triplets per source arc

Use two global anchors `a,c`. For each arc `e:u→v`, create two private taxa `b_e,z_e` and include:

| Purpose | Triplets |
| --- | --- |
| Scaffold | `a b_e|z_e`, `a z_e|c`, `b_e z_e|a`, `c z_e|b_e` |
| Tail guards | `u b_e|a`, `b_e z_e|u` |
| Head guards | `v b_e|a`, `b_e z_e|v` |
| Data | `z_e v|u` |

All nine are distinct, and every triplet contains an arc-private taxon, so blocks cannot overlap. Lean represents the cherry as an unordered finite set, proves the observation map injective, proves every triplet proper, and identifies the block sum with the actual set objective.

If all eight structural triplets hold, the supporting gall is the first separator of the global pair `a,c`. Thus all fully satisfied blocks use the same coordinate, and their data triplets force one common source order. A block missing a structural observation scores at most eight, paying for any possible data gain. Summation gives repair; a canonical one-gall realization gives equality. No agreement of arbitrary private-leaf placements is assumed.

## Scope and verification

This settles the level-one case of the original distinct-unweighted question. Hardness for every fixed level `k≥2` remains open. No dense-input promise is claimed. The attaining network generally has several private leaves below its reticulation and need not be simple. The `17/18` algorithm is for the reduction family, not arbitrary MaxCL-1 inputs.

This is a **manually audited Lean draft**, not a kernel-verified development. No Lean compilation, Comparator execution, or NanoDa execution was performed. The library and Solution contain no proof placeholders or introduced axioms; intentional Challenge placeholders are submission targets. The graph-to-code representation, canonical graph expansion, runtime analysis, and cited complexity results have an explicit boundary in the paper and review record.

Independent source review covered actual-set scoring, shared-pair synchronization, tie refinement, and all constants. Independent actual-DAG checks passed for **48 source instances**, **672 canonical equalities**, **3,504 competitor DAGs**, **9,636 block inequalities**, and **86,724 queried triplets**, including **705 good-block data implications** and **364 graphs with multiple good blocks**. Sources include parallel arcs. The inherited port-semantics audit covers **21,043** graph representatives and **205,728** triplet restrictions. Finite checks corroborate the proof; they do not establish its unrestricted claims.

## Reproduce

From this directory:

```sh
python checks/unweighted_reduction.py checks/example-unweighted-input.json --check -o /tmp/unweighted-example.json
```

The JSON input supplies `n`, an `arcs` list of `[tail, head]` pairs, and an optional `order` permutation of `0..n-1` (default: increasing order). Parallel arcs are allowed; loops are rejected. Isolated vertices are removed and recorded. Output contains the actual distinct triplet set, a canonical network as a directed edge list with leaf labels, and its predicted score. Triplets use an unordered `cherry` pair plus an `outgroup`; taxa `b0,z0` are private to source arc zero, and similarly for later arcs. A zero-arc instance returns an empty set and `network: null` for the trivial case.

The saved example contains a directed three-cycle, a parallel arc, and an isolated vertex. It produces **36 distinct triplets on 13 taxa**, a one-reticulation network, and **35 displayed input triplets**: `8×4+3`. The optional `--check` verifies the emitted DAG and its score by the separate switching/LCA implementation; use it only for small examples because it enumerates all taxon triples. Construction itself uses no display predicate. For library use, import `construct` from `checks.unweighted_reduction` and pass the same dictionary.

The broader saved audits and source/package checks can be reproduced with:

```sh
python checks/unweighted_dag_audit.py
python checks/dag_audit.py
python lean/scripts/sync_challenge_defs.py --check
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
python checks/package.py
```

Python checks use the standard library. Toolchain and Mathlib revisions match the reference layout. When compilation is desired, from `lean/` run:

```sh
lake build
lake env lean scripts/Audit.lean
```

Then run Palomar's Comparator with `palomar/TripletHardness/comparator.json`. The configuration requests NanoDa, but the archive contains **no successful build or verification receipt** and has not been submitted externally.

## Research history

The initial attempt to improve the 2009 exact algorithm's exponential base was stopped: its cross-partition term did not separate into the required subset convolution, and no improved exponent was established. The first successful result proved weighted hardness. The continuation removes weights by making two scaffold leaves private to each arc and synchronizing only through two global anchors. Old weighted modules and checks remain supplementary.

AI agents prepared the manuscript and proof draft for the repository maintainer. No human specialist review or author endorsement is claimed. Updated primary-literature searches did not find an earlier resolution of this level-one APX-hardness question; novelty remains subject to expert review.
