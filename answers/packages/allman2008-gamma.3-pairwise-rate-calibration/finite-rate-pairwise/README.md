# Recovering site rates and an unrooted phylogeny from pairwise distributions

[Draft paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Inference algorithm](infer.py)

For each fixed stationary irreducible reversible substitution matrix and fixed rate law, the pairwise joint distributions identify the unrooted tree, every branch length, the stationary frequencies, the normalized generator and the rate law for almost every choice of positive branch lengths on each topology.

| Candidate rate law, with an optional invariant fraction | Sufficient taxa, any generator | Sufficient taxa, two distinct nonzero decay rates on a binary tree |
|---|---:|---:|
| Yang conditional-mean discrete gamma | 6 | 4 |
| Up to K freely positioned positive rates with unknown weights | 2K + 3 | K + 2 |

The gamma theorem identifies the shape, invariant fraction and number of occupied positive categories, even if the candidate category count has no finite upper bound. The continuous gamma alternative can be included. Free rates require a bound on the number of candidate atoms. Both results concern evolution on one shared substitution tree. No molecular clock is assumed. For an equal-input clock tree an unknown monotone correction can preserve every pair reading, so the branch-length qualification matters.

## Inference

Use Python 3.10+ with NumPy and SciPy. From this directory run one of the following commands on a complete aligned FASTA. The default alphabet is ACGT. The output is JSON containing a Newick tree, distances, the generator, rate estimates and fit residuals. Pairs follow the lexicographic index order of the FASTA records.

~~~sh
python infer.py alignment.fa --family gamma --classes 4
python infer.py alignment.fa --family select
python infer.py alignment.fa --family free --classes 3
~~~

The selector compares continuous gamma with a growing range of discrete category counts. It reports every score. The implementation fits a specified compact parameter box and time cap, configurable with the options in `python infer.py --help`. Strong consistency assumes these bounds contain the truth, growing search resolution and vanishing numerical error. The prototype uses floating-point arithmetic.

## Reproduce the verification

~~~sh
lake exe cache get
lake build
python check_recovery.py --sites 100000 --replicates 5 --select-first
~~~

The Lean 4.19.0 project pins mathlib. [Rigidity.lean](Rigidity.lean) proves finite-law Laplace injectivity, the largest-atom asymptote, mean normalization, isolation of translation collisions for two different finite laws given their analytic inverse change of scale, and normalized dilation rigidity. [Incidence.lean](Incidence.lean) proves the null projection of a regular incidence stratum using the inverse function theorem, differentiable charts, countable localization and Haar measure. The paper constructs the phylogenetic strata and proves the full statistical theorem, including the gamma-bin and tree-reconstruction steps.

The four population checks compare the rate law, generator and all pair distances with independently constructed generating values. Five 100,000-site replicates all returned the generating topology with four categories specified. The fitted shape ranged from 0.694 to 1.585 for a true value of 0.8. Automatic order selection on the first replicate chose two of the four generating categories. These small experiments illustrate the gap between population uniqueness and practical resolution.

Build the paper with two runs of `pdflatex paper.tex` in `paper/`.
