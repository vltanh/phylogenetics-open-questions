# Palomar handoff — nanuq.2

Lean and the exact checkers are tracked directly. The original PR source bundle is preserved in `core_sources.tar.xz` (Git blob SHA `a75d876b4f383b6ac9bf0ea59fb29083c1545cba`). The readable paper is committed directly as `docs/paper.md`. The six-page LaTeX/PDF and full-source ZIP were separately delivered with the ChatGPT research response.

Target module `SplitHexagon.Challenge`, solution `SplitHexagon.Solution`, comparator `lean/palomar/SplitHexagon/comparator.json`, metadata `lean/palomar/SplitHexagon/formalization.yaml`, 27 target headers, source `lean/SplitHexagon/{Defs,Main}.lean`, Lean pin `v4.37.0-rc1`, Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The independent Challenge uses only Mathlib and self-contained copied definitions; the Solution refers to the source module. The manuscript's Euler and frontier lower-bound arguments are not separately kernel-formalized.

Exact checks:
```sh
python checks/verify_five.py
python checks/verify.py
python checks/generate_palomar.py --check
python checks/check_package.py
```

Pinned Lean build and axiom audit:
```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The build and audit passed for all 27 finite targets. The Challenge contains the intentional proof holes. Comparator, NanoDa, specialist review and Palomar submission remain pending. General uniqueness classifications remain open.
