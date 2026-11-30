# Palomar packages: hardness research, second round

The three packages follow the layout of
[`fischer2025-perfect.3-fixing-taxon-extremum`](fischer2025-perfect.3-fixing-taxon-extremum/).
Each contains a draft paper and PDF, a pinned Lean project, Challenge and Solution
modules, Comparator configuration, v0.4 registry metadata, independent checks,
a SHA-256 manifest, and a source archive. There are **39 submitted target
statements** in total.

These are **prepared submission drafts, not accepted or kernel-verified
submissions**. The user requested no compilation. Mathematical arguments and
source correspondence received agent review; proof bodies have been written,
but Lean elaboration, the axiom audit, Comparator, and NanoDa have not run.
Intentional proof holes occur only in the Challenge files. No external
submission has been made.

## Project paths and modules

| Question | Project path | Challenge / Solution module stem | Targets |
| --- | --- | --- | ---: |
| `kececioglu1993.5` | `kececioglu1993.5-greedy-trace-obstruction/lean` | `TraceCut` | 8 |
| `chang2013.1` | `chang2013.1-maximization-hardness/lean` | `TripletMax` | 24 |
| `docker2019.1` | `docker2019.1-common-level-one-trees/lean` | `CommonLevelOne` | 7 |

For each module stem `M`, the configured modules are `M.Challenge` and
`M.Solution`, located at `lean/palomar/M/`. The metadata and Comparator config
are in the same directory. Select the project path in the table, rather than
the repository root, when preparing a Palomar job.

## Packages

- [Alignment source archive](kececioglu1993.5-greedy-trace-obstruction/submission.zip)
  · [paper](kececioglu1993.5-greedy-trace-obstruction/docs/paper.pdf)
  · [metadata](kececioglu1993.5-greedy-trace-obstruction/lean/palomar/TraceCut/formalization.yaml)
- [Species-tree source archive](chang2013.1-maximization-hardness/submission.zip)
  · [paper](chang2013.1-maximization-hardness/docs/paper.pdf)
  · [metadata](chang2013.1-maximization-hardness/lean/palomar/TripletMax/formalization.yaml)
- [Network source archive](docker2019.1-common-level-one-trees/submission.zip)
  · [paper](docker2019.1-common-level-one-trees/docs/paper.pdf)
  · [metadata](docker2019.1-common-level-one-trees/lean/palomar/CommonLevelOne/formalization.yaml)

Each archive extracts into its question directory and includes its own license.
It excludes build caches and contains no compiled Lean objects. Its
`PACKAGE_MANIFEST.json` records source hashes and the verification boundary.

## What was checked

| Package | Independent mathematical / implementation check | Formal-source check |
| --- | --- | --- |
| Alignment | 1,936 exact three-row alignment-DP instances; 956 greedy direction/convention cases; examples through `n=100` | Eight identical Challenge/Solution target statements; theorem-free Challenge import closure; no proof admissions outside Challenge |
| Species trees | 1,068 actual binary trees; 60,039 LCA/restricted-RF identities; 22,149 threshold checks | Twenty-four identical target statements; literal definitions copied from the library; no proof admissions outside Challenge |
| Networks | 160 raw graphs; 560 one/two/three-network intersections; 136,729 observations against direct switching and pruning | Seven identical target statements; theorem-free Challenge import closure; no proof admissions outside Challenge |

The v0.4 metadata schema is checked separately from the mathematics. PDFs were
rendered and visually reviewed. The repository-wide source/package checker
does not invoke Lean or establish actual axiom dependencies:

```sh
python3 scripts/check_hardness_round2.py --archives
```

To repeat metadata schema validation, provide a local copy of the
[official schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json):

```sh
python3 scripts/check_hardness_round2.py --archives --schema /path/to/formalization.schema.json
```

## Pending formal verification

The project files pin Lean `v4.37.0-rc1` and the reference package's Mathlib
revision. These are the intended commands after entering an individual `lean/`
directory; **they were not executed in this round**:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Then run the Comparator command for that project:

```sh
lake env lake comparator --config=palomar/TraceCut/comparator.json
lake env lake comparator --config=palomar/TripletMax/comparator.json
lake env lake comparator --config=palomar/CommonLevelOne/comparator.json
```

Each line belongs to its own project; the three modules are not one combined
Lake package. Comparator is configured to permit only the standard axioms
`propext`, `Quot.sound`, and `Classical.choice`, and to enable NanoDa. This is a
configuration statement, not an observed audit result. A successful elaboration
and Comparator run are still required before describing these drafts as
kernel-verified.

## Exact scope of the drafts

- **Alignment:** actual alignment ranks, exact optimum, literal frontier cuts,
  precedence certificates, recursive burn prefix, and the score of the final
  alignment. The full generic graph-loop refinement is not formalized. The
  literal immediate-precedence result fixes the globally least-cut source
  policy; other policies and the general approximation question remain open.
- **Species trees:** actual LCA duplication, three-leaf cluster RF, exact
  complementary-profile score and decision identities, preserved taxon/shape
  constraints, and approximation arithmetic. Published MaxRTC hardness and
  conventional complexity-class arguments remain cited background. Other gene
  reconciliation costs and complete-taxon inputs are not settled.
- **Networks:** concrete binary-tree substitution and query semantics, derived
  one-switch locality, exact parity equivalence, observable switches, and odd
  closed-walk obstructions. Raw-DAG conversion, classical rooted-triple
  determination, graph-solver completeness/runtime, and counting/cost
  implementation consequences have explicit prose proofs or background status.

The manuscripts provide the declaration-by-declaration correspondence. The
[selection ledger](HARDNESS_ROUND2.md) records priorities, corrected approaches,
and routes parked without a result.

## Rebuilding archives

After editing any package file, rebuild the manifest and archive together:

```sh
python3 scripts/package_hardness_round2.py
python3 scripts/check_hardness_round2.py --archives
```

Archive timestamps and entry ordering are deterministic for the same package
bytes. Regenerating a PDF may change its own metadata and hence its checksum.
