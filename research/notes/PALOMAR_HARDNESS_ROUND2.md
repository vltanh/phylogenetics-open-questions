# Palomar packages: hardness research, second round

The three packages follow the layout of
[`drafts/fischer2025-perfect.3-fixing-taxon-extremum`](../../drafts/fischer2025-perfect.3-fixing-taxon-extremum/).
Each contains a draft paper and PDF, a pinned Lean project, Challenge and Solution
modules, Comparator configuration, v0.4 registry metadata, independent checks,
a SHA-256 manifest, and a source archive. There are **39 comparator target
statements** in total.

The pinned Lean builds and axiom audits passed. Comparator accepted all 39
targets with Lean and NanoDa. The independent Challenge files retain their
intentional theorem placeholders.

## Project paths and modules

| Question | Project path | Challenge / Solution module stem | Targets |
| --- | --- | --- | ---: |
| `kececioglu1993.5` | `drafts/kececioglu1993.5-trace-cut/lean` | `TraceCut` | 8 |
| `chang2013.1` | `drafts/chang2013.1-maximization-hardness/lean` | `TripletMax` | 24 |
| `docker2019.1` | `drafts/docker2019.1-common-level-one-trees/lean` | `CommonLevelOne` | 7 |

For each module stem `M`, the configured modules are `M.Challenge` and
`M.Solution`, located at `lean/palomar/M/`. The metadata and Comparator config
are in the same directory. Select the project path in the table, rather than
the repository root, when preparing a Palomar job.

## Packages

- [Alignment source archive](../../drafts/kececioglu1993.5-greedy-trace-obstruction/variants/kececioglu1993.5-trace-cut/submission.zip)
  · [paper](../../drafts/kececioglu1993.5-greedy-trace-obstruction/variants/kececioglu1993.5-trace-cut/docs/paper.pdf)
  · [metadata](../../drafts/kececioglu1993.5-greedy-trace-obstruction/variants/kececioglu1993.5-trace-cut/lean/palomar/TraceCut/formalization.yaml)
- [Species-tree source archive](../../drafts/chang2013.1-maximization-hardness/submission.zip)
  · [paper](../../drafts/chang2013.1-maximization-hardness/docs/paper.pdf)
  · [metadata](../../drafts/chang2013.1-maximization-hardness/lean/palomar/TripletMax/formalization.yaml)
- [Network source archive](../../drafts/docker2019.1-common-level-one-trees/submission.zip)
  · [paper](../../drafts/docker2019.1-common-level-one-trees/docs/paper.pdf)
  · [metadata](../../drafts/docker2019.1-common-level-one-trees/lean/palomar/CommonLevelOne/formalization.yaml)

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

## Reproducing formal verification

The project files pin Lean `v4.37.0-rc1` and the reference package's Mathlib
revision. Run the following commands from each individual `lean/` directory.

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

Run one command per corresponding Lake package. Comparator permits
`propext`, `Quot.sound`, and `Classical.choice` and uses both kernels.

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
