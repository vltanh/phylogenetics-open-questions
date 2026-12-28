# Reference-free calibration of the AMAP gap factor on negative controls

Ariel Schwartz asks whether AMAP's gap factor can be adjusted automatically when the pair HMM fits poorly and no reference alignment exists. This draft calibrates the number of spurious matches on completely unrelated inputs. It uses raw negative controls and the same fitted scorer for new inputs. The proof permits a misspecified scoring model and requires a stated sampling guarantee for the controls.

- [Draft paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source scope and prior work](SOURCE_AUDIT.md)
- [Calibrator and exact AMAP decoder](checks/gap_calibration.py), [synthetic example](checks/synthetic.py) and [independent checks](checks/verify.py)
- [Draft Lean](lean/GapCalibration/Main.lean), [pinned dependencies](lean/lake-manifest.json) and [Palomar metadata](lean/palomar/GapCalibration/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

From this directory, run the standard-library Python examples.

```sh
python checks/synthetic.py
python checks/verify.py
```

Provide raw null controls and a scorer that returns a `Posterior` with rational match probabilities. `fit_gap_factor` computes the calibrated factor for the chosen count and error level. Supply `delta` only when choosing the tolerance rule for iid controls. Apply `decode` to a target table with the returned factor. An infinite cutoff is explicit abstention. All displayed score ties favor fewer matches. For one match, the procedure uses the exact threshold for a nonempty display. For higher counts it uses a monotone bottleneck threshold. The actual match count can increase when the gap factor rises.

For an authentic but misspecified pair HMM, the neutral factor reports false matches on 246 of 256 possible raw null pairs. From 68 synthetic raw negative controls, the example's 90% confidence tolerance cutoff leaves 20 of 256 null pairs with any match. An exact averaging calculation for the marginal rank rule gives risk about 0.072658. An indistinguishable-raw-law example rules out universally recovering the true AMA-optimal factor under arbitrary misspecification.

The catalogue records a partial answer because the guarantee concerns completely unrelated inputs. Precision among claimed matches inside related pairs, pooled mixed datasets and calibration on biological controls remain open. The draft credits Schwartz, the earlier AMAP and parameter-advising work, and standard rank and tolerance constructions. The-Anh Vu-Le directed the work. OpenAI Codex developed the AMAP-specific construction, manuscript, code, checks and draft Lean statements. Ten Lean proof bodies are unfinished. Lean and Comparator compilation were deferred.
