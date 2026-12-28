# Tree compatibility tests for alignments and split scores

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization](docs/FORMALIZATION.md) · [Theorem map](docs/theorem-map.tsv) · [Verification](VERIFICATION.md) · [Archive](palomar-source.zip)

**Claimed** for `huson2005.3`. [Huson and Bryant](https://doi.org/10.1093/molbev/msj030) ask how to detect conflict that sampling from a tree is unlikely to explain. The alignment test has an explicit sample size for prescribed size and power. For a specified equal mixture of discordant DNA trees, **600 sites give at least 98% power at 5% level**. That guarantee concerns the stated mixture.

## From aligned sites

A quartet yields three products of pair similarities. The test rejects if a product's upper confidence bound is strictly below both other lower bounds. It searches all quartets without fitting a circular order. Under independent identically distributed sites with bounded scores and nonnegative means, calibration covers every law in which the minimum is repeated on every quartet. This includes the binary symmetric and Jukes–Cantor tree models.

For binary patterns on $d=4m$ taxa, the number of sites needed to detect a product gap $\delta$ has order $\delta^{-2}\max\{\log(d/\alpha),\log(1/\beta)\}$ for $0<\delta\le 1/128$ and $0<\alpha,\beta\le1/4$. The lower bound applies to randomized tests of the whole alignment. Positive weakly compatible split models have a detectable gap whenever two active cuts conflict.

Run the [sequence test](checks/sequence.py) on the [synthetic alignment](checks/mixture.fasta) from the package root.

```sh
python3 -B checks/sequence.py checks/mixture.fasta --alpha 1/20 --width 1/10
```

The witness has low pairing `AD|BC`. Its upper product is `793/40500` and the smaller lower product of the competitors is `27547/202500`. Omit `--width` for automatic rational calibration. Use `--alphabet 01` for binary data. The program requires complete equal-length rows. Model violations can cause rejection, and pair means can hide some mixtures.

## From split scores

The split-score experiment uses fixed thresholds, additive noise of a specified law and compatible nonnegative null signals. Its exact worst-case size is the largest chance of any outside exceedance over maximal compatible supports. For independent coordinates on a fixed full circle, a polygon dynamic program computes the answer in cubic arithmetic time.

```sh
python3 -B checks/calibrate.py checks/example.json
```

The supplied diagonal probabilities give size `79/250`. No such error model is presumed for weights estimated from the same alignment or for a fitted NeighborNet order.

## Replay

```sh
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
```

See [verification instructions](VERIFICATION.md) for dependencies and the declaration, kernel and manuscript checks. The [Lean project](lean/SplitTest.lean) and supplementary code are licensed under [Apache 2.0](LICENSE).
