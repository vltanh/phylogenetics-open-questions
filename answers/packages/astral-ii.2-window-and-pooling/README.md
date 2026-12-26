# Short windows and pooled gene alignments in quartet species-tree inference

This is a partial answer to [astral-ii.2](../../../questions/astral-ii.2.json), posed by [Mirarab and Warnow](https://doi.org/10.1093/bioinformatics/btv234) in Section 7, p. i52. The [paper](docs/paper.pdf) compares short windows with whole loci under recombination, then studies how to use an equal site budget when a boundary between segments is known.

In the recombination graph with clocklike Jukes–Cantor mutation, use one deterministic anchor per independent locus. Increasing site density permits shrinking the physical window while increasing the number of sites. For sufficiently dense sampling the resulting estimator is consistent as the number of loci grows. At some fixed parameter choices whole-locus four-point instead favors a wrong quartet.

In a separate model with fixed branch fidelities of $1/2$, random resolution of ties and independent segment topologies, local plurality accuracy favors pooling for lengths 1 to 6 and separate votes for lengths 7 to 15. Allowing a segment to copy its neighbor's topology changes the comparison at a unique probability in $(0,1/2)$ for each length in the latter range. In a single region, pooling wins throughout the tested range. For any fixed copy probability below one, sufficiently long segments favor separate votes in the local limit.

The copy probability describes topology dependence. It does not estimate a recombination rate. Window selection at fixed site density and empirical ASTRAL-II accuracy under linked genealogies remain open.

## Reproduction

Run the exact arithmetic checks from the package directory and the Lean build and audit from `lean/`.

~~~sh
sha256sum -c MANIFEST.sha256
python3 checks/package.py
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
~~~

The [standalone archive](palomar-window-pooling.tar.gz) contains the Lean project. The [proof map](docs/FORMALIZATION.md) distinguishes the verified [Lean statements](lean/WindowPooling/Main.lean) from the stochastic model and limit arguments in the [TeX source](docs/paper.tex). The [source guide](docs/SOURCES.md) identifies the external results. The [Comparator specification](lean/palomar/WindowPooling/comparator.json) pairs the Challenge statements with the Solution. The [audit](lean/scripts/Audit.lean) checks all library and Solution declarations.
