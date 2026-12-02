# A leaf-conditioned Markov chain for the TKF91 star alignment posterior

This answer to [miklos2002.3](../../../questions/miklos2002.3.json) constructs a Markov chain on the original TKF91 star with any number of observed leaves and fixed positive branch times. A chosen leaf provides an independence proposal for the ancestral word by reversibility. The remaining branches supply the Metropolis–Hastings ratio. After refreshing all branch traces by independent stochastic traceback, the output is projected to the original survivor and newborn states.

Each iteration uses separate pairwise dynamic programs. For current and proposed ancestor lengths at most $L$, the scoring and traceback cost is $O((L+1)\sum_i(|y_i|+1))$. The total variation bound after $s\geq1$ iterations is $(1-\Pr(y_{-p}\mid y_p))^s$. The constant depends on the observations and may be small. Rapid optimization of the maximum-likelihood alignment is a separate question.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior-work comparison](RESEARCH.md)
- [Exact rational checker](checks/verify.py)
- [Lean statement draft](lean/README.md) and [standalone Palomar archive](palomar-source.zip) with [SHA-256](palomar-source.zip.sha256)

Run the checker with Python 3.10 or later from this directory using:

    python checks/verify.py

István Miklós posed the question and defined the star alignment. The-Anh Vu-Le directed the research. OpenAI Codex developed the draft argument, checker, Lean statements and Palomar package.
