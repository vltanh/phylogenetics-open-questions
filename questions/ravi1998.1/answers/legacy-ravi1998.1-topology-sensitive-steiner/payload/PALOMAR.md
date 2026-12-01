# Palomar submission package

**Research status: Partial. Formal status: source-reviewed, uncompiled proof draft.**

The exact finite checkers use Python's standard library. The metadata/package
validator also requires PyYAML and jsonschema; install them with
`python3 -m pip install PyYAML jsonschema` in your Python environment.

The structure follows `fischer2025-perfect.3-fixing-taxon-extremum`. The substantive proof development is in this directory; it is not a wrapper around an external formalization.

## Submission coordinates

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Repository project path | `ravi1998.1-topology-sensitive-steiner/lean` |
| Project path after extracting the standalone archive | `lean` |
| Challenge module | `SteinerTopology.Challenge` |
| Solution module | `SteinerTopology.Solution` |
| Comparator config | `palomar/SteinerTopology/comparator.json` |
| Metadata | `palomar/SteinerTopology/formalization.yaml` |
| Lean/toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Targets | Twelve, listed in Comparator and `FORMAL_SCOPE.md` |
| Permitted standard axioms | `propext`, `Quot.sound`, `Classical.choice` |

Challenge imports Mathlib only and includes verbatim copies of the finite-law and tree definitions. Solution imports the canonical library, without importing Challenge. Both modules state the same targets. The interface generator also prepares an axiom-audit script. Comparator/NanoDa are configured but have not been executed.

## Source and metadata checks

From the question directory:

```sh
python3 lean/scripts/sync_interfaces.py --check
python3 checks/verify.py
python3 checks/package.py
python3 checks/package.py --check
```

`package.py` writes a deterministic `submission.zip`, its `SOURCE_MANIFEST.sha256`, and `submission.sha256` in this directory. The archive includes the paper, canonical proof draft, independent interfaces, dependency pins, metadata, executable checks, and review notes. It excludes downloaded literature PDFs, dependency caches, build products other than the paper PDF, and the archive itself. `--check` verifies the current source hashes and archive bytes; it does not compile Lean or contact Palomar.

## Deferred formal verification

The following are instructions for a future verification run, **not a report of commands executed for this draft**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SteinerTopology/comparator.json
```

The deliberate Challenge placeholders must be excluded from proof-admission counts. The permitted-axiom list is a verification policy, not an already executed theorem-dependency audit. Source review cannot guarantee elaboration success.

No Palomar account action, external submission, acceptance, DOI, or publication is claimed. The PR and its immutable commit can be used as the submission revision after downstream review.
