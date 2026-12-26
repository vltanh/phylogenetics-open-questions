# Palomar handoff — nanuq.2

Lean and executable checker text sources are in `core_sources.tar.xz` (Git blob SHA `a75d876b4f383b6ac9bf0ea59fb29083c1545cba`). **First run `python unpack_sources.py` in this directory.** This unpacks `checks/`, `lean/` and pinned dependencies. The readable paper is committed directly as `docs/paper.md`. The six-page LaTeX/PDF and full-source ZIP were separately delivered with the ChatGPT research response.

Target module `SplitHexagon.Challenge`, solution `SplitHexagon.Solution`, comparator `lean/palomar/SplitHexagon/comparator.json`, metadata `lean/palomar/SplitHexagon/formalization.yaml`, 27 target headers, source `lean/SplitHexagon/{Defs,Main}.lean`, Lean pin `v4.37.0-rc1`, Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The independent Challenge uses only Mathlib and self-contained copied definitions; the Solution refers to the source module. The manuscript's Euler and frontier lower-bound arguments are not separately kernel-formalized.

Exact checks:
```sh
python checks/verify_five.py
python checks/verify.py
python checks/generate_palomar.py --check
python checks/check_package.py
```

Pending formal verification (not executed):
```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SplitHexagon/comparator.json
```

Review transitive pins before claiming a reproducible build. Challenge sorries are intentional; the Solution and implementation were statically scanned for admissions. Compilation, kernel/axiom checking, Comparator/NanoDa, human expert review and external Palomar submission are **not done**. Scope status is **Partial** for general uniqueness; the explicit finite obstruction/classification claims are **Claimed** mathematical results only.
