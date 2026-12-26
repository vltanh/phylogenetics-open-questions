# Full rate-mixture likelihood for empirical amino-acid matrices

## Match to the source

Le and Gascuel's Eq. (8) sums site log likelihoods over training
families. Eq. (10) partitions the sites by a preliminary rate
classification and uses one conditional tree likelihood per site.
Eq. (6), proposed on p. 1317, replaces each contribution with
\(\log\sum_c w_{ic} L(x\mid T_i,b_i,r_{ic}Q)\), with family tree
\(T_i\), branch lengths \(b_i\), shared matrix \(Q\), and discrete
rate categories \((r_{ic},w_{ic})\). For their discrete gamma model,
the \(w_{ic}\) are equal. Their reported attempt to fit this objective
had problems with local optima.

Minh et al. use this summed likelihood in QMaker (Fig. 1, Eq. (1)
and Table 1, pp. 1049–1050). Preliminary single-family analyses
select tree topologies and rate models. In the joint fit, the
topologies are supplied and each family retains its rate mixture.
BFGS fits 189 relative exchangeabilities and 19 stationary-frequency
parameters, and the procedure alternates with family-wise
branch-length optimization. The discrete-gamma case gives the
requested objective and QMaker also permits other rate mixtures.

The final paper (pp. 1050–1051) reports that Q.LG was fitted to
3,412 families in the original training set. In the direct
comparison, Q.LG fit 281 and LG fit 219 of the 500 original test
families better. In a separate ablation that switched to
site partitioning within the QMaker pipeline, Q.LG fit 331 of
the 500 families better than the resulting Q_RHAS. These are observed
fit comparisons. The optimizer supplies a numerical local fit.

[Le and Gascuel, 2008](https://doi.org/10.1093/molbev/msn067) ·
[Minh et al., 2021](https://doi.org/10.1093/sysbio/syab010)

## Native smoke check

The two included alignments each have six synthetic taxa and
200 sites. Run from this directory with the official IQ-TREE
2.3.6 Linux Intel executable on the path. The archive SHA-256 is
`47389ea3b32c5fb61fba1a2b65c0ea057467d71f39a51fc4c4624927f200786d`.

```sh
iqtree2 -S loci -m LG+G4 -nt 1 -nstop 20 --prefix first -seed 1317
iqtree2 -S first.best_model.nex -te first.treefile --model-joint GTR20+FO -nt 1 --prefix joint -seed 1317
```

The first run reported combined log likelihood \(-4041.427\).
The second linked 208 free parameters, retained a separate
GTR20+FO+G4 fit for each tree and reported \(-3547.568\). These are
training scores on a workflow fixture.

[IQ-TREE release](https://github.com/iqtree/iqtree2/releases/tag/v2.3.6)
