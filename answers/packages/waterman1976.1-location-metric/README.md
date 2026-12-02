# Edit metrics that charge for the spacing of mutations

This draft gives a partial answer to `waterman1976.1`. An ordered alignment charges for the number of unchanged letters before each substitution, insertion or deletion. The resulting minimum is a metric for every nonnegative nondecreasing spacing charge when the indel price is uniform and at most the substitution price. A second condition permits arbitrary extended-alphabet metric edit prices. The paper gives exact prefix recurrences and a quadratic-time affine case.

The model uses single-letter edits, permits consecutive opposite gap columns, and gives the final matching run no charge. The exact historical block and unequal-replacement rules, spacing coordinate, terminal convention and calibrated edit probabilities remain outside the result.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/sources.md)
- [Exhaustive checks](checks/verify.py), run with Python 3. The checks compare the two dynamic programs against every alignment of binary words of length at most four for the relevant prices. They also check 119,164 triangle inequalities.
- [Lean core](lean/LocationMetric/Core.lean), with Lean 4 v4.37.0-rc1 and Mathlib pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Seven theorem proofs remain `sorry`. The code has not been compiled.
- [Standalone Palomar source](palomar-source.zip), containing the Lean and Mathlib pins, theorem challenge and solution files, Comparator configuration, metadata, paper and checks. The solution points to the unfinished core proofs.

The question is due to Waterman, Smith and Beyer, building on the information model of Reichert, Cohen and Wong. The-Anh Vu-Le directed the catalogue research. OpenAI Codex derived and drafted the results and prepared the code and checks.
