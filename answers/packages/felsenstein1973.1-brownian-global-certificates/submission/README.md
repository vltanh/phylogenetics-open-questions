# Palomar submission bundle

**Status: Partial research result; source-reviewed, uncompiled Lean draft.**

`brownian-certificates-palomar.tar.gz` contains one self-contained question directory with the paper, proof sources, independent Challenge/Solution, comparator, metadata, pinned Lean/Mathlib manifests, exact checker, examples, and audits. `package-manifest.json` lists source hashes; `bundle.sha256` checks the archive. The archive has deterministic member order and timestamps.

The structure follows `fischer2025-perfect.3-fixing-taxon-extremum`. It is prepared for later checking and submission. **No Palomar submission has been made, and no acceptance or kernel verification is claimed.**

## Entry points

| Purpose | Path from the unpacked question directory |
| --- | --- |
| Paper | `docs/paper.pdf` |
| Independent challenge | `lean/palomar/BrownianCertificates/Challenge.lean` |
| Solution | `lean/palomar/BrownianCertificates/Solution.lean` |
| Comparator configuration | `lean/palomar/BrownianCertificates/comparator.json` |
| Formalization metadata | `lean/palomar/BrownianCertificates/formalization.yaml` |
| Lean project root | `lean/` |
| Axiom audit source | `lean/scripts/Audit.lean` |
| Exact checker | `checks/certificate.py` |
| Verification limitations | `docs/verification.md` |

The Challenge contains 20 intentional theorem holes and imports only Mathlib. Shared definitions are copied from the proof library and checked byte-for-byte. The Solution has the same 20 target signatures and imports the proof library. Its source and the library have zero admissions in a static scan; this says nothing by itself about elaboration.

## Later checking steps

From the question directory, run:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 lean/scripts/check_interfaces.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Then run the installed Comparator workflow against `palomar/BrownianCertificates/comparator.json`, with NanoDa enabled as requested in that configuration. The permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`; an actual computed axiom audit is pending. Follow the receiving Palomar service's current upload interface for this prepared project. Its submission API and authentication are not embedded in this package.

The source package is already complete for that review step; the known limitation is that the user requested a draft without compilation. If elaboration reports errors, correct the proof implementation while preserving the independent target signatures and paper assumptions, then rerun all relevant checks before claiming formal verification.

## Rebuild

From the question directory:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=docs docs/paper.tex
python3 submission/build_package.py
```

The package script excludes build caches, TeX auxiliary files, and the archive itself. It adds a copy of its source manifest to the archive. The repository's Apache-2.0 license is included.
