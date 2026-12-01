# Testing the drop in mean correlation along a Sokal–Michener admission path

**Claimed under a supplied conditional candidate model.** Sokal and Michener start with the most correlated pair and add the remaining taxon most correlated on average with the current group. They used an empirical drop in successive admission levels to set the group limit. This package gives an exact tail for that drop, conditional on the full seed-and-admissions search up to the tested entry. [Catalogue question](https://github.com/vltanh/phylogenetics-open-questions/tree/main/questions/sokal1958.1) · [Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex)

## What the test measures

Fix a proposed prefix, including the identity of the final entrant. Holding the other standardized rows fixed determines the preceding group's mean vector. Its direction is the reference axis for this prefix. Holding the candidate's transverse direction fixed leaves a single angular coordinate. Every greedy comparison becomes a polynomial inequality of degree at most two in a half-angle variable. With (M) comparisons, the entire selection event has at most (2M) candidate interval boundaries.

For an independent, rotationally uniform candidate in the centered character space of dimension (d), the axial coordinate is twice a beta variable with equal shapes ((d-1)/2), minus one. The method returns the beta mass in the selected intervals beyond the observed drop, divided by their total mass. Against other calibrated membership models, substitute the appropriate conditional angular law. The moment counterexample gives directions with identical covariance and different level laws. The original article leaves the sampling model unspecified. The theorem for the adaptive drop and an exact conditional cutoff appears alongside its formal statement. [Manuscript, Theorems 4 and 6](docs/paper.pdf) · [Joined Lean theorem](lean/SokalDrop/Greedy.lean)

## Running the test

The input is a numeric CSV with one nonconstant taxon per row and complete, equally weighted characters in the columns. Taxon indices begin at zero. The default demonstration has six taxa and seven characters.

```sh
python -m venv .venv
.venv/bin/pip install -r checks/requirements.txt
.venv/bin/python checks/selective.py
.venv/bin/python checks/selective.py data.csv --step 4
.venv/bin/python checks/selective.py data.csv --scan 0.05
.venv/bin/python checks/verify.py
```

In the reproducible example the seed is (0,4), followed by taxa 2 and 5. The fourth-entry drop is approximately 0.582. The fixed-group tail is 0.5324 and the tail conditional on the actual prefix and transverse direction is 0.1871. The implementation compares floating-point quadratic roots and evaluates beta interval masses using SciPy. Near-tied scores, nearly coincident roots and vanishingly small selection probabilities may need higher precision. The numerical check compared interval decisions with 4,880 independent full greedy reruns across 80 proposed prefixes.

The scan stops at the first signal with equal preassigned error budgets across the full growth path. Its familywise guarantee requires a joint null giving valid unconditional per-step budgets. The independent spherical model for every taxon is one example. The spherical null tests whether a candidate's drop is unusually large for that model. Testing departure from a specific same-group or character-dependence model requires its own conditional law. Later levels of the 1958 hierarchy recompute correlations between composite groups, which calls for a model of those composite inputs.

## Prior work

The original scan on page 1424 specifies the seed, admission rule and consecutive-level drop. The classical spherical projection law supplies the beta null. Gao, Bien and Witten give a selective cluster-mean contrast for hierarchical clustering. Kimes and colleagues use simulation to test dendrogram branches. Clarke and colleagues test multivariate structure using similarity profiles and permutations. Searches for the catalogue identifier and combinations of Sokal–Michener, variable-group, admission correlation, selective inference and drop significance found no prior PR for this question or primary source giving the tested drop's quadratic selection region. The paper credits the existing sphere and selective-inference results. [Sokal and Michener (1958)](https://www.biodiversitylibrary.org/part/385476) · [Cai, Fan and Jiang (2013)](https://jmlr.org/papers/v14/cai13a.html) · [Gao, Bien and Witten](https://doi.org/10.1080/01621459.2022.2116331) · [Kimes et al.](https://doi.org/10.1111/biom.12647) · [Clarke, Somerfield and Gorley](https://doi.org/10.1016/j.jembe.2008.07.009)

## Formal proof and Palomar

| Paper | Lean |
| --- | --- |
| Theorem 1, resultant and fixed-group distribution | [Geometry](lean/SokalDrop/Geometry.lean) and [Law](lean/SokalDrop/Law.lean) |
| Theorem 2, seed and all admissions | [Selection](lean/SokalDrop/Selection.lean) and [Greedy](lean/SokalDrop/Greedy.lean) |
| Theorem 3, finite root algorithm | [Roots](lean/SokalDrop/Roots.lean) |
| Theorem 4, selected drop and calibrated test | [Greedy](lean/SokalDrop/Greedy.lean) and [Law](lean/SokalDrop/Law.lean) |
| Theorem 5, preassigned scan budgets | [Law](lean/SokalDrop/Law.lean) |
| Theorem 6, equal-covariance counterexample | [Counterexample](lean/SokalDrop/Counterexample.lean) |

The twenty [Challenge/Solution statements and metadata](lean/palomar/SokalDrop/) cover all six theorems. The axiom audit checked 212 declarations. The spherical null is specified in its classical beta polar representation. The relation to rotation-invariant surface measure is attributed to the literature. [Contribution record](docs/CREDITS.md)

```sh
tectonic docs/paper.tex
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SokalDrop/comparator.json
```

The standalone source tree is the entire question directory and includes its [root license](LICENSE). Use `lean` as the Lake project, `lean/palomar/SokalDrop/comparator.json` for Comparator and `lean/palomar/SokalDrop/formalization.yaml` for metadata.
