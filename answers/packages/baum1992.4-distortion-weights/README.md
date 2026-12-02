# Fixed MRP weights from pairwise cluster distortion

Baum proposed using Farris's inconsistency measure to compare source trees and set binary-factor weights before the combined analysis. Farris later gave the per-character distortion formula as observed extra steps divided by the maximum possible extra steps. Wood applied it to the group-membership characters of one tree on another. The 1972 meeting abstract cited by Baum was located bibliographically. Its full text could not be verified, so this package uses Farris's explicit published formula. [Baum (1992), Note 2, p. 5](https://doi.org/10.2307/1222480), [Farris (1989), p. 417](https://evoluscope.fr/phylographe/biblio/Farris1989.pdf#page=1), [Wood (1994)](https://doi.org/10.1111/j.1096-0031.1994.tb00184.x).

For each binary factor from a source tree, score it on every other source tree using its states on the shared leaves. A comparison contributes when at least two observed leaves carry each state. The loss is the excess parsimony steps divided by the smaller state count minus one. A factor with average loss $\overline d$ gets weight $w=1-\theta\overline d$, with $0\leq\theta<1$. Its average loss is zero when there are no informative comparisons. The weights are fixed before the composite tree search. An optimum of the resulting score has unweighted excess at most $1/(1-\theta)$ times the unweighted optimum. [Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex)

The implementation accepts nested tuples of labelled trees, with one string per leaf and two or more children per internal tuple. For rooted inputs, apply the same artificial outgroup to every tree with attach_outgroup before calling profile_weights. The routine returns exact rational weights and each directed comparison's informative-factor count. The code computes weights and scores candidates. The manuscript's guarantee applies when the weighted objective is minimized exactly. [Implementation](checks/distortion_weights.py)

Run the checks with Python 3.10 or newer.

    python checks/verify.py
    python checks/package.py --check

The scoring routine agrees with exhaustive internal assignments and pruning in 729 cases. A six-taxon example has the same RF distance from the reference in two comparisons, with distinct distortions $1/2$ and $1$ and resulting weight $5/8$ at $\theta=1/2$.

This is a partial result for the 1972 proposal. It implements the verified later distortion formula and proves a score bound for one weighting rule. Its statistical accuracy under particular models of source-tree error remains open. TNT's symmetric coefficient compares entire trees and published bootstrap MRP uses source-clade support. [TNT change log](https://www.lillo.org.ar/phylogeny/tnt/BugFixes.htm) · [Bootstrap MRP](https://doi.org/10.1080/10635150120358)

The [standalone Palomar source archive](submission.zip) includes the pinned Lean project, six compared statements, the manuscript and the checks. The library and Solution build, and all six targets satisfy the standard Lean axiom policy. [Statement audit and verification scope](docs/REPORT.md) · [Credits](docs/CREDITS.md)
