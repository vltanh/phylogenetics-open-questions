# Local statistically dominant paths with arbitrary gap penalties

A local path starts and ends at paired positions. The algorithm ranks eligible endpoints by the sum of their path weights divided by their path count. Traceback follows a branch of highest conditional average and returns a path with weight at least the chosen endpoint average. Starts and ends may be masked, and a lower bound on the number of paired positions can be imposed.

The arithmetic recurrence allows arbitrary nonnegative segment gap weights. For length-only weights, a divide-and-conquer row schedule reduces the sums to polynomial products. The manuscript states the resulting arithmetic bound as a function of the multiplication cost.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact reference](checks/local.py), [path enumeration](checks/verify.py), and [segment-specific replay](checks/independent.py)
- [Lean scope and replay](LEAN.md) and [standalone source](palomar-source.zip)

T. Gregory Dewey formulated the local extension and gave the global path-count normalization and long-run transitions. [Dewey (2001), Sections 3–5 and 7](https://doi.org/10.1089/106652701300312931)
