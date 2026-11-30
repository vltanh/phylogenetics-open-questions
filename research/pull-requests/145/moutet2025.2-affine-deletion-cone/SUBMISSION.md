# Palomar draft submission package

The archive contains one question directory's complete manuscript, Lean source,
independent Challenge/Solution, official-schema metadata, checks and provenance.
It follows the reference layout of fischer2025-perfect.3-fixing-taxon-extremum.

| Field | Value |
| --- | --- |
| Question | moutet2025.2 |
| Title | A sharp affine-cost region for earliest deletion reconstruction |
| Project path from repository root | moutet2025.2-affine-deletion-cone/lean |
| Project path inside archive | lean |
| Challenge module | AffineDeletion.Challenge |
| Solution module | AffineDeletion.Solution |
| Metadata | lean/palomar/AffineDeletion/formalization.yaml |
| Comparator config | lean/palomar/AffineDeletion/comparator.json |
| Theorem targets | 22 |
| Lean / Mathlib | v4.37.0-rc1 |
| Current verification | source review, static alignment audit, exact finite Python checks |
| Lean compilation / kernel / Comparator / NanoDa | not run |
| Palomar submission | not sent |

## Checks already performed

From this directory:

~~~sh
python3 checks/solver.py
python3 checks/independent_review.py
python3 lean/scripts/sync_targets.py --check
python3 checks/validate_metadata.py
python3 checks/build_submission.py
sha256sum -c submission.zip.sha256
~~~

The metadata validator uses the official v0.4 JSON schema copied into checks/.
It requires Python jsonschema and PyYAML; other checks use the standard library.
The archive builder verifies that archived bytes equal the source files and
records a SHA-256 digest for every included source in the manifest.

The proof development and Solution contain zero sorry, admit or added axiom
declarations. The Challenge has exactly 22 intentional theorem placeholders and
no holes in definitions. Its definitions and target signatures are checked
against the source, independently of importing the source proof library.

## Formal checks prepared for the next stage

The user requested an uncompiled draft. These commands are documented but
**have not been executed**:

~~~sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AffineDeletion/comparator.json
~~~

Comparator is configured to allow only propext, Classical.choice and Quot.sound,
and to enable NanoDa. These are configuration restrictions, not claims about an
axiom audit that has already run. The eventual checker may require a working
Comparator installation and bubblewrap, as in the reference project.
Elaboration errors may remain until the Lean project is built.

## Manuscript and archive regeneration

~~~sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
~~~

From the question directory, rebuild the archive after any included file changes:

~~~sh
python3 checks/build_submission.py
~~~

## Scope

The main result settles universal optimality and uniqueness of the earliest
deletion estimator for all minimum-degree classes, with an exact edge-dependent
certificate and all-optima criterion. It is a partial answer to the original
affine-cost extension question. It does not establish a polynomial algorithm or
hardness theorem for every affine parameter, nor solve asymmetric costs when
insertions and deletions are both permitted.

The paper's numbered mathematical results follow the proof scripts' definitions
and arguments. The O(Nm) running-time statement is a conventional mathematical
analysis; Python refinement and machine-level complexity are outside the Lean
targets. See docs/verification.md for the exact correspondence and limitations.
