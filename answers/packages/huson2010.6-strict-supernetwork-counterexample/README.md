# Strict supernetwork consensus can retain incompatible splits

**Question `huson2010.6`: claimed refutation of the stated compatibility conjecture.**
The counterexample was independently reproduced from the quartet graphs. The pinned Lean
build, elaborated axiom audit, and both Comparator kernels passed.

Huson, Rupp and Scornavacca conjectured that strict filtering of Z-closure candidates
from partial trees always leaves compatible splits ([2010, §11.2, p. 271](https://doi.org/10.1017/CBO9780511974076)).
Four quartet trees give a counterexample:

| Input tree | Taxa |
| --- | --- |
| `ad ∣ bc` | `a,b,c,d` |
| `ac ∣ bd` | `a,b,c,d` |
| `ab ∣ ce` | `a,b,c,e` |
| `ab ∣ de` | `a,b,d,e` |

Two operations on disjoint pairs of input splits produce `abd | ce` and `abc | de`.
Each split is supported by **all four relevant trees**: one restriction is internal
and three are pendant. Their four intersection cells are `ab`, `d`, `c`, `e`, so
they are incompatible. The package supplies a complete 14-step in-place run starting
from **all 16 distinct input edge splits**, including pendant edges. Its terminal
array contains only complete splits. The strict output is exactly the five pendant
splits plus the two incompatible splits.

This is a counterexample to the literal fixed-array source algorithm, and does not
reuse an overwritten parent. Reversing a split's displayed orientation has no effect.

## Strengthening and boundaries

- **Any nonempty taxon blocks:** replace each of `a,b,c,d,e` by an arbitrary nonempty
  finite block. The inflated inputs remain tree split encodings; the same Z relations
  yield two complete, unanimously supported, incompatible splits. The formal theorem
  covers these relations and identities, not a formalized terminal run at every size.
- **Persistence:** once a complete split appears, subsequent valid Z operations leave
  it unchanged. The source's existing termination argument supplies continuation for
  the block construction; the five-taxon terminal run is certified explicitly.
- **Coverage repair:** four-cell taxon coverage guarantees compatibility of every
  unanimously supported full split family, regardless of its candidate generator.
  This is the classical four-way partition property in split coordinates, credited
  to Steel–Sanderson. No necessary condition for Z-specific outputs is claimed.

The source counts pendant restrictions as support; the witness follows that convention.
No smallest-taxon, fewest-tree, all-execution-order, or complete classification claim
is made. The full conjecture receives a negative answer; identifying the exact successful
coverage patterns or filtering rules remains future work.

## Paper and Lean map

The manuscript is [`docs/paper.tex`](docs/paper.tex), with the rendered companion
[`docs/paper.pdf`](docs/paper.pdf). All numbered results use the same finite-set
statements and arguments as the Lean formalization.

| Paper | Declaration in `StrictSupernetwork.Main` |
| --- | --- |
| Theorem 1: actual quartet encodings, all initial splits | `input_trees_valid` |
| Theorem 1: productive 14-step trace and complete terminal array | `source_algorithm_trace` |
| Theorem 1: strict acceptance and incompatibility | `strict_counterexample` |
| Theorem 1: exact seven-split output | `exact_strict_output` |
| Lemma 2: complete-split persistence | `full_first_persists`, `full_second_persists` |
| Theorem 3: arbitrary nonempty block obstruction | `arbitrary_block_counterexample` |
| Theorem 4: sufficient coverage repair | `four_cell_coverage_suffices` |

The proof represents trees by their split encodings. Their general equivalence with
unrooted tree graphs is classical background (Huson–Rupp–Scornavacca, Theorem 5.3.2),
not an added Lean axiom. The base quartet graphs and block-expanded graphs are also
constructed directly by the independent Python checker.

## Checks completed

```sh
python3 checks/verify.py
python3 lean/scripts/check_source.py
```

The independent check extracts edge splits from literal connected acyclic labelled
graphs. It checks the four inputs, all 16 initial splits, 14 productive array operations,
the exact seven-split strict output, and 243 block-expanded profiles (each block size
from one to three). The source audit checks eight exact Challenge/Solution statement
headers, theorem-free canonical definitions, and zero proof holes or added axioms in
the proved source. The Challenge intentionally contains eight `sorry` placeholders.

The concrete certificates use transparent finite checks that Lean evaluates in the
kernel. The exact-output proof checks both orientations of each terminal split and
each of the five pendant splits. Its candidate lemma covers every possible output
of the formal strict filter.

Use the pinned Lean environment to reproduce the build and axiom audit.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StrictSupernetwork/comparator.json
```

Lean `v4.37.0-rc1` and the reference package's Mathlib dependency manifest are pinned.
The elaborated audit checked 174 project declarations using only the standard
axioms `propext`, `Quot.sound`, and `Classical.choice`. Palomar Comparator
accepted all eight targets in Lean and NanoDa.

## Palomar layout

`lean/palomar/StrictSupernetwork/` contains the independent Challenge, proved
Solution, Comparator configuration, and `formalization.yaml` v0.4. The Challenge
imports only `StrictSupernetwork.Defs`, which imports Mathlib and contains no theorem
or lemma declarations. It does not import the proof library.

A submission uses `huson2010.6-strict-supernetwork-counterexample/lean` as its project
path. The verified package includes v0.4 metadata for external submission.

## Sources and provenance

- Huson, Rupp and Scornavacca (2010), [book DOI](https://doi.org/10.1017/CBO9780511974076):
  Algorithm 11.2.1, Definition 11.2.2, and the conjecture on pp. 269–271.
- Huson, Dezulian, Klöpper and Steel (2004), [original Z-closure paper](https://doi.org/10.1109/TCBB.2004.44).
- Steel and Sanderson (2010), [four-way partition/decisiveness theorem](https://doi.org/10.1016/j.aml.2009.08.009).

A targeted search on 2026-11-29 found no earlier resolution of this precise conjecture;
this is not an exhaustive novelty certification. OpenAI Codex agents found and checked
the witness and prepared the manuscript and Lean draft. External expert review remains
outstanding. The catalogue's original question text is preserved.
