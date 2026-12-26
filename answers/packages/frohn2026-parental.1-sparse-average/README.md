# Average quality of parental parsimony bounds under sparse random insertions

For [Frohn’s simulation question](https://doi.org/10.2139/ssrn.7070483), a birth and death tree retains its extinct tips. Ordered vertex pairs propose arcs subject to the binary tree-child rules and reticulation depth at most one. Each tip receives an independent uniform state. For `n ≥ 8` tips and `r ≤ n/8` insertion requests, the following estimates apply.

* The mean relative deficit of Formulation 1’s LP is `O((r/n)(1 + log(n/r)))` for positive `r`, uniformly in the alphabet size.
* For binary labels the mean excess of the ApproxPPS factor over one satisfies the same upper bound. For each fixed finite alphabet with at least two states it tends to zero if `r = o(n)`.
* On any binary-character network in this graph class the LP has a half-integral optimum. Its deficit in score units is at most the reticulation count, with equality possible for a single reticulation.

The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the constants and model. The [source audit](SOURCE_AUDIT.md) relates the probability law to the generator and the ApproxPPS rules. The bounds do not resolve average quality for a fixed positive insertion density or for greater reticulation depth.

## Verification

The [proof map](docs/FORMALIZATION.md) links the mathematical claims to the [Lean project](lean/README.md), [Comparator configuration](lean/palomar/SparsePPS/comparator.json) and [alignment](lean/palomar/SparsePPS/formalization.yaml). The native binary network proof and accepted height law are direct. For the average-case bounds Lean proves conditional finite-law statements. The paper derives the hypotheses from graph geometry, independent labels and the source algorithm.

In a Python 3.11 or newer environment run

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/verify.py
python3 -B checks/touch.py
python3 -B checks/sync_palomar.py --check
```

[Insertion histories](checks/touch.py) check the charge for a first hit and the expected sizes of the subtrees born at each split. [Exact enumeration](checks/verify.py) evaluates the [binary objectives](src/binary_depth_one.py) in half-cost units and compares them with independent [native programs](checks/native_models.py). The [probability checks](checks/estimates.py) test the height recurrence, eligibility of later insertions, finite-alphabet pairing and sibling bounds. The one-insertion laws use rational arithmetic and retry to acceptance. Native numerical solves use SciPy and a tolerance of `1e-8`.

The [standalone source archive](submission/palomar-submission.tar.gz) has a [SHA-256 manifest](submission/SHA256SUMS).
