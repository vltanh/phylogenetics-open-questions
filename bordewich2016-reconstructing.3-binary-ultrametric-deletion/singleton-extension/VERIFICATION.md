# Verification and limitations

- Tests: `python3 checks/verify.py` (Python standard library). Exact rational matrix enumerations, tree distances, independent brute-force deletion minima, FPT decisions, greedy approximation, and the prior graph reduction.
- Recorded outputs are `checks/RESULTS.json`; the source tests are reproducible and use deterministic seed 20261130. Exact numbers correspond to these loops.
- Package validation: `python3 checks/check_interfaces.py` checks the three theorem signatures, source admission tokens, source metadata, and uploaded archive CRC if available.
- Lean source/metadata/Challenge/Solution are **uncompiled**. All mathematical statements about positive network support trees and constructive binary ultrametrics are paper-level only, not Lean declarations.
- The original 39-target PR #460 hardness package is unchanged. No Palomar, comparator, NanoDa or external review is claimed.
