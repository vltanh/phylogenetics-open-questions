# The last covered triple determines phylogenetic decisiveness

[Read the draft paper](paper.pdf) · [LaTeX source](paper.tex)

Sample each taxon independently at each locus with probability $p$, and suppose the observed subtrees are exact restrictions of one unrooted binary tree. A locus supports a triple if it contains all three taxa and a fourth taxon. With probability tending to one, the last triple to obtain its $r$-th support marks the first time every pair of trees disagrees at $r$ or more loci. This holds for any sequence of positive sampling probabilities and every fixed positive integer $r$.

For fixed $0<p<1$, ordinary universal decisiveness takes asymptotically $3\log n/[-\log(1-p^3)]$ loci. The draft gives the critical-window law, the very sparse regimes, the sharp worst-case leading coefficient for one unknown tree, a finite heterogeneous-coverage bound, and an exact certificate and reconstruction procedure for suitable observed matrices.

## Extensions

The note on [correlated taxon coverage](correlated-decisiveness/README.md) gives sharp laws in specified correlated coverage models. The note on [edge contraction and gene-tree discordance](discordance-and-collapse/README.md) treats within-locus edge contraction, local gene-tree discordance, and a separated-branch multispecies coalescent family. The note on [one specified tree](fixed-tree-decisiveness/README.md) gives critical-window results for specified fixed tree families. The present manuscript's whole-locus adversarial error guarantee assumes a shared exact tree word before corruption.

## Verification

From this directory, with Lean 4.19.0 and Python 3.10 or later:

```sh
lake exe cache get
lake build
python check_small.py
```

| File | Verified content |
|---|---|
| [Cuts.lean](Decisiveness/Cuts.lean) | A transversal face dominates each cut under the intersection condition. Elementary cuts count supported faces exactly, giving equivalent distance quotas on every surviving subprofile. |
| [Distance.lean](Decisiveness/Distance.lean) | An ordinary separation criterion on arbitrary subprofiles transfers to a minimum-distance criterion. The application uses Steel–Sanderson’s published tree theorem. |
| [Sampling.lean](Decisiveness/Sampling.lean) | A failed quota has an unordered triple-deficit or four-locus witness. Its probability is bounded by the sum of the corresponding event probabilities for any measure on coverage matrices. |
| [Overlap.lean](Decisiveness/Overlap.lean) | The strict overlap inequality for arbitrary face size and number of fresh taxa, used for the dense Poisson limit. |
| [Fixing.lean](Decisiveness/Fixing.lean) | The rooted-triple profile distinguishes all 15 five-leaf trees, computed from their internal splits. |
| [FiniteExample.lean](Decisiveness/FiniteExample.lean) | Exact rational arithmetic for the 1000-taxon, 165-locus probability bound. |
| [check_small.py](check_small.py) | Independent exhaustive checks using tree splits and partitions on 98,336 coverage profiles. |

The manuscript contains the proofs of the sparse partition estimate, the Poisson approximation, the stopping-time theorem, and the fixed-tree bounds. These asymptotic results are outside the current Lean formalization. The checked theorems use no proof placeholders or project-specific axioms.

Build the manuscript with two runs of `pdflatex paper.tex`.
