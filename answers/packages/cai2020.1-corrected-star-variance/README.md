# A network with smaller limiting quartet-outlier variance than the star

At level 0.05 and every $n\ge6$, the star fails to minimize the limiting variance of the quartet-outlier statistic. A network with equal inheritance into two populations separated for $\log 3$ coalescent units has strictly smaller variance for complete independent loci. The Pearson gap has a positive lower bound uniform in $m\ge24$. The same strict limiting comparison holds for the likelihood-ratio and Qlog tests.

The network makes the individual quartet topologies uniform, just as the star does. Its six-leaf restrictions change the dependence between quartets sharing two taxa. A quadratic count statistic detects the change and yields a gap independent of the sample size once $m\ge24$.

The model uses a fixed true candidate and independent inheritance. Quartet marginals and three-taxon overlap laws agree. Two-taxon overlap correlations are $6/25$ for the star and $23578/98415$ for the network. The refutation concerns star optimality. The smaller numerical expression in the source's equation (5) remains a separate open lower-bound question.

## Reading the result

The [draft](docs/paper.pdf) and [source](docs/paper.tex) describe the network, the restricted genealogy laws, the independent-locus count recursion and the limiting argument. The [proof map](docs/FORMALIZATION.md) distinguishes the finite inequalities from the probabilistic application. The [verification instructions](VERIFICATION.md) cover the Lean build, Comparator, the axiom audit and the executable cross-checks.

The conjecture and definitions come from [Cai and Ané, Section 4.2](https://doi.org/10.1093/bioinformatics/btaa863). The [article and supplement](https://par.nsf.gov/servlets/purl/10225145) give the outlier rules and the proposed joint distributions.
