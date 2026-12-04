# Joint Yule clade laws beyond cherries and pitchforks

Question `bauman2026-basis.3` asks for stronger information about the joint counts of larger clades under the Yule model. For any fixed set of clade sizes, this draft supplies an exact finite recurrence, all-order mixed cumulants with an explicit exact linearity threshold, a lattice local central limit theorem, and a relative-error saddlepoint formula near the limiting mean. The formulas count the root when its size is marked.

The proof uses the uniform ordered Yule root split, a generating-function pole represented by a linear differential equation, and independent fixed-size subtrees. A rotation inside one such subtree gives each unit coordinate difference. This permits uniform multivariate point-probability estimates and corresponding laws for fixed integer linear balance scores.

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean status](docs/FORMALIZATION.md) · [Palomar source archive](submission/palomar-submission.tar.gz)

Run `python3 checks/verify.py` with Python 3.11 or later. The standard-library checker compares with direct leaf growth, computes rational mixed cumulants, checks the formal power series, and compares saddlepoint values with exact probabilities. The saved output is in [results.json](checks/results.json). Run `python3 checks/package_submission.py` to rebuild the archive.

Daniel J. Bauman and Noah A. Rosenberg posed the question. The-Anh Vu-Le directed the draft research, with OpenAI Codex assistance in developing the argument, implementation, and Lean statements. See the paper for the distinctions from earlier exact cherry–pitchfork recurrences and joint weak limit theorems.
