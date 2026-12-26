# Verification and limitations

- Tests: `python3 checks/verify.py` (Python standard library). Exact rational matrix enumerations, tree distances, independent brute-force deletion minima, FPT decisions, greedy approximation, and the prior graph reduction.
- Recorded outputs are `checks/RESULTS.json`; the source tests are reproducible and use deterministic seed 20261130. Exact numbers correspond to these loops.
- Package validation: `python3 checks/check_interfaces.py` checks the three theorem signatures, source admission tokens, source metadata, and uploaded archive CRC if available.
- The pinned build and local axiom audit passed for the three Solution targets. The manuscript gives the results on positive network support trees and constructive binary ultrametrics.
- The main hardness package has its own [verification record](../VERIFICATION.md). Comparator and NanoDa validation are pending for the supplement.
