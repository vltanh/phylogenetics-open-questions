# Sequence length for Buneman reconstruction from local quartets

For binary Jukes–Cantor trees on $n\ge5$ leaves with bounded positive edge lengths, exact Buneman reconstruction from locally inferred quartets takes $\Theta_{f,g}(e^{8g(n-1)/3}\log(1/\delta))$ sites in the worst case for failure probability $0<\delta\le1/4$. The lower bound applies to any local quartet procedure. Corrected four-point calls achieve the upper bound.

The [manuscript](docs/paper.pdf) gives the two model trees, the local information comparison and the count of near-diameter leaf pairs. It also specializes Martyn and Steel's Theorem 3.1 to the setting of bounded individual edges. The TeX source is [here](docs/paper.tex).

Run the independent finite checks with Python 3.11 or later.

```sh
python checks/verify.py
```

The [draft Lean project](lean/) pins Lean and Mathlib, and the [standalone source archive](submission.zip) includes the Palomar metadata, challenge and solution, dependency manifest and paper source. The four unfinished proofs in `QuartetExponent/Main.lean` concern the near-diameter pair count, the local sequence-length lower bound, the nearby-pair classifier and the corrected four-point guarantee. The challenge has four corresponding placeholders. Lean and Comparator execution were deferred.

Katherine St. John, Tandy Warnow, Bernard M. E. Moret and Lisa Vawter posed the question in Section 5.7 of their 2003 paper. Iain Martyn and Mike Steel proved the related quartet limit. The-Anh Vu-Le directed the study. OpenAI Codex developed the draft argument, checks and formalization.
