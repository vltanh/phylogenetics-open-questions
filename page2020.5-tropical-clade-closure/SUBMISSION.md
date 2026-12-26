# Palomar submission package: page2020.5

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. The archive contains the complete question directory, including the paper, pinned Lean project, independent Challenge, Solution, metadata, checks, and license.

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Branch | `research/page2020-5-clade-closure-20261129` |
| Project path in repository or extracted archive | `page2020.5-tropical-clade-closure/lean` |
| Challenge module | `CladeClosure.Challenge` |
| Solution module | `CladeClosure.Solution` |
| Independent targets | 49 |
| Comparator configuration, relative to project | `palomar/CladeClosure/comparator.json` |
| Registry metadata, relative to project | `palomar/CladeClosure/formalization.yaml` |
| Lean and Mathlib release | `v4.37.0-rc1` |
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Source question snapshot | `source-question.json` |

## Review status

**Overall catalogue status: Partial.** The individual-clade component received authoring, coordinating, and cross-agent review. The joint extension received authoring-agent and coordinating-agent mathematical/source review. The claimed results characterize joint clade feasibility and optimal common margins, provide exact complete-topology queries, and encode general finite-coordinate max-plus feasibility using positive fully binary inputs. Exact computational checks and the self-contained static audit passed. The coordinating agent built and reviewed the expanded paper.

The proof draft is **uncompiled**. Lean elaboration, kernel verification, executable axiom auditing, Comparator/NanoDa verification, and independent human review are pending. The intended `sorry` placeholders are confined to Challenge; the library and Solution have no source proof holes or added axioms. The manuscript and README identify every classical-background interface and the exact formal coverage. This is a prepared submission draft; nothing has been submitted to Palomar.

The Challenge imports only Mathlib and copies both shared definition files verbatim. All 49 target signatures match the library. Graph-potential sufficiency, integer strictness, the bounded sparse witness, finite-entry padding, and the actual positive binary encoding are proved in source. Classical rooted-tree/topology-cell and game correspondences, NextClosure, Python execution, and bit/runtime accounting are explicitly identified as background or outside Lean. The exact policy-enumeration reference solver has an explicit size limit and makes no polynomial worst-case running-time claim.

## Local checks

Run from this question directory:

```bash
python3 -m pip install -r requirements.txt
python3 checks/source_audit.py
python3 checks/verify.py
python3 checks/verify_joint.py
python3 checks/joint.py checks/joint-example.json --output checks/joint-example-result.json
```

The first audit is self-contained, invokes the independent target synchronization check, verifies both literal definition blocks and 49 statements, strips nested Lean comments before checking the library and Solution, and validates the metadata against the bundled v0.4 schema. It never invokes Lean. The exact mathematical checks use only the Python standard library.

## Archive integrity

Run these commands from the question directory:

```bash
python3 checks/package_submission.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-submission.zip.sha256
```

`MANIFEST.sha256` covers the source files and PDF. The ZIP includes that manifest; its separate SHA-256 file covers the ZIP itself. Build caches, TeX intermediates, and the archive itself are excluded from the archive inputs. Rebuild it after an edit with `python3 checks/package_submission.py`.

## Prepared verification commands

After extracting the archive, use the project path above. These commands are provided for the next verification stage and were not run for this draft:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CladeClosure/comparator.json
```

Comparator and its sandbox dependencies must be available for the final command. The metadata's standard-axiom list is the permitted set, pending execution of the audit. See `README.md` for the mathematical results, limitations, and exact computational reproduction commands.
