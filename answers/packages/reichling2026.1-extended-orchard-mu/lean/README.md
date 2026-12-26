# Lean verification

The project proves the terminal reticulation row for a valid graph whose leaf has the specified reticulation parent. It also proves the retained-endpoint weight-loss identity with the stated degree and path-count bounds. The manuscript supplies recognition of all reducible pairs, graph transport and strong encoding. The latter graph statements are also stated in [OpenGoals.lean](WeightedOrchardMu/OpenGoals.lean).

```bash
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/WeightedOrchardMu/comparator.json
```
