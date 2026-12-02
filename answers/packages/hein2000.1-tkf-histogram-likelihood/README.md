# A faster exact TKF91 likelihood for homopolymer pairs

For a pair in which one sequence is a homopolymer, the full TKF91 likelihood depends on the other sequence only through its letter counts. A coefficient recurrence evaluates it in linear arithmetic time for a fixed alphabet, compared with Hein et al.’s quadratic grid. The result also applies when all used substitution rows agree on the opposite sequence’s observed letters. It retains all alignments and the stationary probability factor. [Hein et al. (2000), Eqs. (1)–(5) and Fig. 8](https://doi.org/10.1006/jmbi.2000.4061)

The same arithmetic gives the likelihood, gradient, and Hessian in one pass when the transition weights and their derivatives are supplied. This eliminates displaced finite-difference probes, including on the original grid for arbitrary pairs. The size of the general grid and the optimizer’s trial count remain open. The coefficient recurrence uses signed intermediate values, so the complexity statement counts exact arithmetic operations.

The exact rational checker compares 1,350 grid calculations with the direct descendant-family sum and 630 compressed joint-likelihood, gradient, and Hessian calculations with the grid. It also covers 378 nonconstant-source pairs with common rows on the target support. In a 150-by-154-letter example on x86-64 Python 3.14.10, five evaluations gave median times of 0.0023 s for the coefficient method and 0.1138 s for the grid, with identical rational output. This benchmark measures two exact Python implementations on that pair.

- [Draft paper](docs/paper.pdf), [TeX](docs/paper.tex), and [source comparison](docs/sources.md)
- [Exact replay](checks/verify.py), [recorded counts](checks/results.json), and [benchmark](checks/benchmark.py)
- [Draft Lean](lean/TkfHistogram/Core.lean) and [standalone Palomar source package](palomar-source.zip)

From the package directory, run `python3 -B checks/verify.py` for the exact replay or `python3 -B checks/benchmark.py` for the optional timing comparison. The Python scripts use the standard library and Python 3.10 or later.

The seven Lean proof obligations cover the histogram identity, the joint probability factor, the polynomial derivative and coefficient step, and the product, inverse, and locality rules for derivatives. The generating-series proof, work bounds, and connection from continuous-time transition laws to the grid are developed in the manuscript. Lean and the Comparator have not been compiled.

Hein, Wiuf, Knudsen, Møller, and Wibling posed the question and supplied the scalar recursion. Thorne, Kishino, and Felsenstein developed TKF91. OpenAI Codex derived and documented the coefficient method under The-Anh Vu-Le’s direction.
