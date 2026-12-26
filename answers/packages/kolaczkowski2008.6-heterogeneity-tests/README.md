# Certified heterogeneity tests for rooted F81 mixtures

This draft partially answers **kolaczkowski2008.6**. It tests whether several
kinds of heterogeneity are needed to explain the same independent leaf-pattern
sample. The model permits finite mixtures of rooted F81 trees with shared or
unshared edge retentions and composition blocks, zero-weight classes and
classes that produce constant patterns. It reports tests of observable
distribution families.

- [Paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work](SOURCE_AUDIT.md)
- [Rational certifier](checks/certify.py) and [tests](checks/verify.py)
- [Draft Lean targets](lean/HeterogeneityTests/Main.lean) and
  [standalone Palomar archive](submission/palomar-submission.tar.gz)

Run with Python 3.10 or later and no external Python packages.

    python checks/certify.py checks/example.json
    python checks/verify.py

Each input lists the named leaves, a state count, ordered patterns coded as
zero-based state indices, a level and a splitting budget. Each null contains
a finite list of parameter-box models. A model gives one block of mixture
weights and a rooted tree with a root simplex per class. An internal node is
a list of outgoing edges, and a leaf is its name. Each edge names one scalar
retention block and one simplex composition block. Intervals are supplied as
pairs of rational strings. Repeated names tie whole blocks. Point intervals
fix parameters. All cases within a null are included in the likelihood bound.

The program reports lower and upper bounds on the maximized null likelihood.
It rejects only when the upper bound is smaller than the level times the
common Laplace predictive likelihood. A finite budget can leave a true or
false null unrejected. Equal likelihoods for different parameterizations
cannot distinguish class histories. Results assume iid pattern observations
in a prescribed order, the named model families, and one common predictable
numerator across hypotheses. Large-tree performance, general GTR analyses,
dependent-site sampling and model calibration outside those assumptions are
outside the present package.

The ten draft Lean targets have explicit unfinished proofs. Lean and
Comparator runs were deferred. The toolchain and Mathlib are pinned in the
standalone project. Bryan Kolaczkowski and Joseph W. Thornton posed the
question. The Project Lead directed the work, and OpenAI Codex assisted with
source review, proofs, code, checks and draft Lean. See [LICENSE](LICENSE).
