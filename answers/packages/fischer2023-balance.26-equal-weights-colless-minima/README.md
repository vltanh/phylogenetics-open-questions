# Equal-weights Colless minima

The result answers [Fischer et al., Chapter 14](https://doi.org/10.1007/978-3-031-39800-1_14).
An exact integer algorithm gives the minimum equal-weights Colless index and
the number of minimizing unordered binary trees at every size. The optimal
root splits form a grammar that generates each minimizing shape. Sharp
bounds give closed minimum values and unique minimizing shapes for sizes
\(2^k+1\) and \(3\cdot2^k\).

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Python algorithm and shape generator](checks/minima.py)
- [Lean proofs](lean/I2Min/Main.lean), [structural bounds](lean/I2Min/Bounds.lean)
  and [Palomar metadata](lean/palomar/I2Min/formalization.yaml)

To reproduce the ten-leaf example with Python 3, run from this directory.

~~~sh
python3 -c 'import sys; sys.path.insert(0, "checks"); from minima import minimize; raw, counts, splits = minimize(10); print(raw[10] / 8, counts[10], splits[10])'
~~~

The output gives 3/32, two minimizers and smaller child sizes 2 and 4.

Run the following command in the Lean project with the pinned toolchain.

~~~sh
cd lean
lake build
~~~

The ten targets cover the minimum value, shape grammar, unordered
multiplicities, linear certificates, both sharp bounds and their equality
cases, and the ten-leaf example. Lean, NanoDa and verified Con-Ron accepted
the targets. The manuscript gives the arithmetic complexity analysis.
The independent Palomar Challenge supplies the statements for comparison.

Research directed by The-Anh Vu-Le and developed with OpenAI Codex.
