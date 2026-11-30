# Palomar submission package

**Prepared draft. Catalogue status Partial; new obstruction theorems Claimed. Lean uncompiled.**

The package follows the repository's
`fischer2025-perfect.3-fixing-taxon-extremum` layout. Its mathematical proof is
in `docs/paper.tex`; the rendered PDF is included when produced. The Lean
project is in `lean/`, with the reference Lean/Mathlib toolchain pinned to
`v4.37.0-rc1` and all dependency commits recorded in `lake-manifest.json`.

## Submission entry points

| Item | Path relative to this directory |
| --- | --- |
| Challenge module | `lean/palomar/StochasticConsensus/Challenge.lean` |
| Solution module | `lean/palomar/StochasticConsensus/Solution.lean` |
| Comparator configuration | `lean/palomar/StochasticConsensus/comparator.json` |
| Formalization metadata v0.4 | `lean/palomar/StochasticConsensus/formalization.yaml` |
| Paper–Lean correspondence | `docs/CORRESPONDENCE.md` |
| Literature and repository audit | `docs/SOURCES.md` |
| Source audit | `checks/source_audit.json` |
| Mathematical finite checks | `checks/verification.json` |
| Archive | `submission/delucchi2020.3-probabilistic-consensus.tar.gz` |
| Source manifest | `submission/manifest.sha256` |
| Archive digest and status | `submission/package.json` |

Challenge and Solution independently import only `Mathlib`. Both use namespace
`StochasticConsensusChallenge` and identical literal definitions. The Solution
is generated directly from the proof library; it does not import the Challenge
or replace copied structures with aliases. The Comparator has 36 theorem targets.
The Challenge's 36 placeholders are intentional; the Solution and proof library
have none. Only Lean's standard `propext`, `Classical.choice` and `Quot.sound`
are permitted by the configuration.

The separate five-taxon application retains the published deterministic
obstruction as an explicit `no_deterministic` hypothesis. The new four-taxon
obstruction instead encodes binary input hierarchies, restrictions, relabelings,
profile symmetries and the cluster cover literally, with no external
impossibility hypothesis. No external result is silently declared as an axiom.

## Reproduce the prepared package

From this question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/source_audit.py
python3 checks/package.py
python3 checks/package.py --check
```

The source audit needs PyYAML and jsonschema. The mathematical checks and archive
builder use Python's standard library. The vendored v0.4 schema comes from
`mathlib-initiative/formalization.yaml/schema/v0.4.schema.json`; it is included
so metadata validation does not depend on a later network fetch.

If any Lean source is edited, run `python3 lean/scripts/sync_palomar.py` before
the checks. Render or edit the paper before the final `checks/package.py` call;
the archive includes its PDF automatically if present. The archive excludes
build debris and its own output directory and uses fixed timestamps, ownership,
modes and gzip metadata. It embeds `MANIFEST.sha256` for all payload files.

## Execution boundary

No Lean compilation, kernel axiom audit, external Comparator execution, or
Palomar submission was performed. These facts are explicit in the metadata and
machine-readable reports. The package is ready for the submission/validation
workflow, not an assertion of acceptance by that workflow.

For a later authorized compilation pass, the project provides ordinary Lake
targets and an axiom audit:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The Comparator configuration identifies `StochasticConsensus.Challenge` and
`StochasticConsensus.Solution`. Any subsequent build or submission result should
be recorded separately from the present source-review status.
