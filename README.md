# The largest increase between successive widths

**Claimed for fischer2023-balance.51.** Integer recurrences give the exact distribution and the two requested moments of the modified maximum difference in widths, at every leaf count (nge2). They count signed increases of the full level sizes. At four leaves the mean and variance are (6/5,4/25) under uniform labelled sampling and (4/3,2/9) under Yule sampling. [Original question, p. 307](https://doi.org/10.1007/978-3-031-39800-1_23)

A uniform tree's signed gain has (p)-th moment at most a constant times (n^{p/4}(\log n)^{p/2}). The Yule lower scale exceeds (n^{1/2}) with probability tending to one. This gives a consistent test for the two laws from one observed gain. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research and verification audit](docs/REPORT.md) · [Width PR](https://github.com/vltanh/phylogenetics-open-questions/pull/607) · [Width-to-height PR](https://github.com/vltanh/phylogenetics-open-questions/pull/608)

```sh
python3 checks/gain.py 100 uniform
python3 checks/gain.py 32 yule
python3 checks/verify.py
```

The [Palomar sources](lean/palomar/WidthIncrease/) include eleven compared statements. Each implementation proof remains an explicit hole. Lean compilation and kernel checking were deferred.
