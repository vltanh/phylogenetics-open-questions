# Sequence length for Buneman reconstruction from local quartets

For binary Jukes–Cantor trees on $n\ge5$ leaves with fixed edge bounds $0<f<g$, exact Buneman reconstruction from locally inferred quartets takes $\Theta_{f,g}(e^{8g(n-1)/3}\log(1/\delta))$ sites in the worst case for failure probability $0<\delta\le1/4$. The lower bound applies to every randomized quartet procedure given the corresponding four sequences. Corrected four-point calls achieve the upper bound.

The [manuscript](docs/paper.pdf) gives the two model trees, the local information comparison and the near-diameter leaf-pair bound. The [source and proof audit](docs/source-audit.md) relates these claims to the published results. The [TeX source](docs/paper.tex) accompanies the PDF.

Run the finite checks from the package directory.

```sh
python -B checks/verify.py
python -B checks/independent.py | diff - checks/independent-results.json
```

The [Lean project](lean/) proves the conditional divergence and sample-bound inequalities, corrected-distance and four-point margins, and endpoint counting and tail steps. The [standalone archive](submission.zip) contains the pinned project. In the extracted directory run `lake build`, `lake env lean scripts/Audit.lean`, and `lake env lake comparator --config=palomar/QuartetExponent/comparator.json`.

Katherine St. John, Tandy Warnow, Bernard M. E. Moret and Lisa Vawter posed the question. Iain Martyn and Mike Steel proved the related quartet limit. The-Anh Vu-Le directed the study.
