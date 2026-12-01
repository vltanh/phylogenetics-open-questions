# Shortest common supersequence with bounded insertions per input

**Partial for bordewich2020.19.** The search returns an exact shortest common supersequence in fixed-parameter time for the maximum number of insertions per input word. At each step, one uncovered word gives a short list of possible single insertions. The full edit-distance center and median string problems remain open here. [Original Dagstuhl question, §4.1](https://doi.org/10.4230/DagRep.9.10.134)

Read the [paper](docs/paper.pdf), its [TeX source](docs/paper.tex) and the [proof and check report](docs/REPORT.md). The [Lean definitions](lean/InsertionRadius/Defs.lean) specify the branching algorithm. The [Palomar package](lean/palomar/InsertionRadius) has an independent Challenge, Solution wrappers, metadata and Comparator configuration.

Run `python3 -B checks/verify.py` to repeat the exhaustive finite tests. The Python solver uses only the standard library.
