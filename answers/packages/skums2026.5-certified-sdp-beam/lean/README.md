# SDPBeam

The Lean library and Solution check the arithmetic parts of the certified BME beam. The row bound assumes sorted entries, nonnegative weights and the mass caps. The frontier interval assumes the root lower bound and coverage by the incumbent, discarded and unresolved branch bounds.

```bash
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/SDPBeam/comparator.json
```
