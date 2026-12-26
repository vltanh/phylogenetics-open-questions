# Species-tree prior sensitivity in joint gene-tree posteriors

A partial answer to `liu2007.2` in [Liu and Pearl (2007), Discussion, pp. 512–513](https://doi.org/10.1080/10635150701429982). The [paper](docs/paper.pdf) gives exact posterior reweighting, a test for sensitivity of joint gene summaries, a sharp worst-case locus bound for known finite candidates, and a synthetic coalescent example in which a prior change reverses the most probable species topology and alters the joint gene law while preserving every one-locus gene marginal. A change from a birth–death prior to a morphology-informed prior on empirical data is still untested here.

- [TeX](docs/paper.tex)
- [Source and prior-work audit](docs/RESEARCH.md)
- [Exact rational checks](checks/verify.py) and [results](checks/results.json)
- [Lean statements and proof draft](lean/palomar/JointPrior/Solution.lean)
- [Standalone Palomar sources](submission.zip) and [archive checksum](submission.zip.sha256)

Run `python3 -B checks/verify.py` from this directory with Python 3.10 or later. The check uses only the standard library and no input data. To rebuild the archive, run `python3 -B checks/build_submission.py`. For an exact authoring environment use Lean 4.37.0-rc1 and the Mathlib git revision pinned in `lean/lakefile.toml` and `lean/lake-manifest.json`. All eight proof bodies are unfinished. Lean and Comparator compilation were deferred. See [SUBMISSION.md](SUBMISSION.md) for target mapping.

Liang Liu and Dennis K. Pearl posed the question. The-Anh Vu-Le directed the work. Codex assisted with the literature audit, manuscript, Lean draft and checks. Rannala and Yang's published species-outcome comparison has its own catalogue record.
