# Felsenstein’s proposal for protein maximum likelihood

**Literature resolution for `felsenstein1981.3`.** Kishino, Miyata and Hasegawa (1990) used twenty amino-acid states, a Dayhoff transition model, and independent branch lengths to evaluate and compare protein trees. The subsequent ProtML implementation reported a 183-taxon application. [Published answer](https://doi.org/10.1007/BF02109483) · [ProtML monograph, §5.1.2](https://stat.sys.i.kyoto-u.ac.jp/titech/class/doc/csm96.pdf)

The [manuscript](docs/paper.pdf) and [TeX](docs/paper.tex) connect the published calculation to the 1981 question. The [verification report](docs/REPORT.md) describes the hypotheses, tests and unfinished proof. The [Lean project](lean/) and [Palomar source files](lean/palomar/ProteinPruning/) contain four uncompiled theorem targets. One implementation proof has an explicit placeholder.

From this directory, run the exact-arithmetic comparison with `python -B checks/verify.py`.
