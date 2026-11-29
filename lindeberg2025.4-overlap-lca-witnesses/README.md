# Small LCA witnesses from bounded cluster overlap

**Partial answer to `lindeberg2025.4`, with algorithmic consequences for `.3`
and `.5`.** The main result extends the source paper's no-three-overlapping-clusters
case to an arbitrary bound on pairwise cluster overlap. The package contains a
paper, complete draft Lean proof terms, an exact executable witness solver, and
a Palomar submission package following `fischer2025-perfect.3-fixing-taxon-extremum`.

**Status:** mathematically reviewed by research agents and independently checked
on small finite instances. Lean compilation, kernel audit, Comparator, and
Palomar submission have **not** been run. This is an uncompiled Lean draft, not a
claim of machine verification or a complete solution of the source questions.

## Results

For a finite DAG, order vertices by descendant ≤ ancestor. Its leaves are the
minimal vertices, and `C(v)` is the set of leaf descendants of `v`. Two clusters
overlap when they intersect and neither contains the other. Write `ω` for the
maximum number of distinct pairwise overlapping vertex clusters.

1. **Sharp structural bound.** Every inclusion-minimal leaf witness for a vertex
   to be an LCA, or the unique LCA, has size at most `max(2, ω)`. A minimal witness
   of size `s ≥ 3` forces `s` distinct pairwise overlapping obstruction clusters.
   Every witness therefore contains a witness satisfying the bound. The result
   holds in arbitrary finite DAGs, with no regularity or unique-root assumption.
2. **Exact source-model reduction.** The LCA obstruction clusters are `C(w)` for
   `w < v`; unique-LCA obstruction clusters are `C(w)` for `¬(v ≤ w)`. The latter
   include incomparable vertices. Restricting these clusters to `C(v)` and
   retaining the distinct inclusion-maximal ones preserves every witness.
3. **Exact algorithm and common-size criterion.** With `m = |C(v)|` and `q`
   reduced obstruction clusters, a subset-mask dynamic program computes the
   minimum witness in `O(m 2^q)` mask operations after preprocessing. Bit-operation
   cost includes the cost of a `q`-bit mask. If the minimum is `μ`, the complete
   witness-size spectrum is `[μ,m]`; this upward-closure fact is credited to the
   original paper. One size works for all inner vertices precisely when all
   local problems are feasible and `max μ ≤ min |C(v)|`. The smallest common
   size is then `max μ`. With no inner vertices, all sizes in the source domain
   `1,…,|X|` are allowed.
4. **Sharpness in the original predicates.** For every `n ≥ 3`, the regular
   Hasse DAG on the full set, all co-singletons, and all singletons has overlap
   number `n` and a root whose only leaf witness is the full `n`-leaf set. Lean
   explicitly proves the singleton-label, actual vertex-cluster, overlap-number,
   and witness-cardinality correspondence. These examples are regular DAGs;
   no binary-network or indegree-one-leaf claim is made.

The overlap result gives an XP enumeration bound in `ω`; the mask algorithm is
fixed-parameter tractable in `q`. These are different parameters. General
minimum-witness optimization remains NP-hard by the source paper. The package
does not settle fixed-parameter tractability in `ω` or claim a new hardness proof.

## Files and proof correspondence

- [Draft paper](docs/paper.tex), with [rendered PDF](docs/paper.pdf).
- [Canonical definitions](lean/LCAWitness/Defs.lean): theorem-free definitions of
  finite-set witnesses, actual finite-poset LCA predicates, and the recurrence.
- [Palomar Challenge](lean/palomar/LCAWitness/Challenge.lean),
  [Solution](lean/palomar/LCAWitness/Solution.lean),
  [Comparator configuration](lean/palomar/LCAWitness/comparator.json), and
  [v0.4 metadata](lean/palomar/LCAWitness/formalization.yaml).
- [Executable solver](checks/solver.py), [independent checker](checks/verify.py),
  and [recorded results](checks/results.json).
- [Source audit](docs/source-audit.md) distinguishes prior results from this draft.

| Paper statement | Lean module and declarations |
| --- | --- |
| Lemma 1: unique minimal common ancestor equals least common ancestor | `Posets.unique_iff_unique_minimal` |
| Lemma 2: exact obstruction characterization | `Posets.leaf_witness_iff` |
| Theorem 3: private obstruction clique | `SetWitness.private_obstructions` |
| Corollary 4: minimal bound and bounded subwitness | `SetWitness.minimal_witness_bound`; `Posets.leaf_witness_bound`, `minimal_leaf_witness_bound` |
| Proposition 5: restriction and maximal-obstruction pruning | `SetWitness.reduced_obstructions_preserve` |
| Proposition 6: exact spectra and common size | `SetWitness.spectrum_interval`, `common_exact_size` |
| Theorem 7: DP semantics, optimality, infeasibility, source-witness bridge, state count | `Dynamic.minCover_correct`, `minCover_some_spec`, `minCover_none_iff`, `witness_dp_correct`, `dp_state_count` |
| Theorem 8: actual Hasse-DAG sharpness | `Transport.sharp_hasse_overlapNumber`, `sharp_hasse_witness` |

All declarations are in namespace `LCAWitness`; the module prefixes in the table
identify files. The independent Challenge imports only Mathlib, copies the
canonical definitions byte for byte, and has 15 intentional target holes.
The library and Solution have no `sorry`, `admit`, custom axiom, or `native_decide`.
The Solution has exactly the Challenge's target signatures. Static equality is
checked by the script below; elaboration and kernel acceptance remain untested.

The formal DAG model is its finite reachability partial order. Edge-list
preprocessing and constructing cover arcs are outside Lean. The Lean evaluator
implements the recurrence directly; the Python solver memoizes those states.
The formal state count does not claim a machine-level runtime proof.

## Reproduce the executed checks

From this directory, with Python 3:

```sh
python3 checks/verify.py
python3 checks/solver.py checks/example.json
python3 lean/scripts/check_package.py
```

The independent checker exhausts all **1,109** topologically ordered DAGs on at
most five vertices, **11,130** vertex/mode decisions, **689** small mask instances,
and sharp examples for `n = 3,…,12`. Its oracle directly enumerates minimal
common ancestors, independently of the algorithm's obstruction characterization.
It also checks every inclusion-minimal witness in those graphs. These finite
checks support the implementation and are not proofs of the universal results.

Input JSON has `vertices` and `arcs`; arcs point from ancestors to descendants.
The solver rejects cycles and returns a minimum witness, its whole size spectrum,
and the all-inner-vertices common-size result for both LCA notions. The example
has a three-leaf root requiring size three and lower inner vertices with only
size-two witnesses, so no size works for all its inner vertices.

For optional metadata schema validation, install `PyYAML` and `jsonschema` and run:

```sh
python3 lean/scripts/check_package.py --schema /path/to/v0.4.schema.json
```

## Deferred Lean and Palomar validation

Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the reference package.
The following are the intended next validation commands; **they were not run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LCAWitness/comparator.json
```

Comparator requires its own supported environment, including `bubblewrap`.
The package is organized for submission, with independent targets and declared
standard permitted axioms, but successful submission validation is not claimed.

## Attribution and scope

The original problem is Lindeberg and Hellmuth, *Simplifying and Characterizing
DAGs and Phylogenetic Networks via Least Common Ancestor Constraints*,
*Bulletin of Mathematical Biology* **87** (2025), 44,
[doi:10.1007/s11538-025-01419-z](https://doi.org/10.1007/s11538-025-01419-z).
Its Lemma 3.3 gives upward closure; its N3O results give the overlap-number-at-most-two
special case; its Section 7 proves NP-completeness. These are credited prior work.
Two later primary papers are also audited in `docs/source-audit.md`.

Prepared using OpenAI Codex research agents for The-Anh Vu-Le. No source-author
endorsement, human review, journal acceptance, or comprehensive novelty search
is claimed. The remaining source questions are not marked solved by this draft.
