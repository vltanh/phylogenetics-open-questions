# Which missing taxa prevent an unrooted tree from being identified?

The draft *The last covered triple determines phylogenetic decisiveness* asks for the probability that exact restrictions at independent, incompletely sampled loci uniquely identify **one specified tree**. Each taxon appears at each locus with probability $p$. A competitor may be any other binary tree on the same labels. [Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Source question](../discordance-and-collapse/independent-coverage/paper.pdf)

At fixed $p$, let $K$ be the number of three-leaf sides of edge splits in the target tree. Put $a=1-p^3$ and $b=1-2p^3+p^4$. The difference between the probability that all $K$ triples have been seen and the probability of identifying the tree is at most

$$
\binom m4(1-p^4)^n+54(n-3)b^m .
$$

Consequently, if $K/n^{\log a/\log b}$ tends to infinity and $Ka^m\to\lambda$, the exact limiting success probability is $e^{-\lambda}$. This includes arbitrary binary backbones with every leaf replaced by a rooted three-leaf subtree. The proof recovers every quartet in a definitive system even if one of its nonpendant faces is missing. The location of the fixed-$p$ transition for trees with few pendant triples remains open in general.

For a fixed number $m$ of loci, there is a sharp high-coverage law for **every tree shape**. Let $J$ count leaf pairs separated by at most three unit edges. The success probability is $\exp[-N_m(1-p)^m]+o(1)$ with

$$
N_m=n+(2^m-2)J+(3^m-3\cdot2^m+3)K.
$$

With two loci this coefficient is $n+2J$. The manuscript proves that, with high probability in the window, every rival differs within a portion of the tree with at most $m$ missing incidences.

## Verification

From this directory, using the pinned Lean 4.37.0-rc1 toolchain, run

```sh
lake exe cache get
lake build
python3 verify.py
```

[FixedTree.lean](FixedTree.lean) proves the exact inclusion–exclusion probability for arbitrary finite trees, taxa and loci, the five-leaf repair classification, the vanishing pair-error estimate in the worst-tree window, and the exponential limit of the independent pendant factor. The general repair construction and the high-coverage reduction from all rival trees to the three obstruction types have manuscript proofs.

The [independent checker](verify.py) enumerates all labelled binary trees on five to seven taxa and compares 98,940 full-rival deletion profiles. It finds repairing fifth taxa in all 132,000 nonpendant face cases. On five taxa, direct enumeration of all 32,768 three-locus matrices gives the same probability as the finite formula.

Build the manuscript with two passes of `pdflatex paper.tex`.
