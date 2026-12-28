# The quadratic fluctuation of the maximum rooted quartet index

For an unlabelled rooted binary tree, the index counts four-leaf restrictions of the balanced shape. Write $M(n)$ for its maximum at order $n$. The draft proves
\[
168M(n)=3n^4-14n^3+21n^2-10n-D(n),
\]
where $D(n)$ is three times the sum of $m^2-1$ over every odd order $m$ in the recursively balanced tree. The quotient and remainder by $2^d$ determine the contribution at depth $d$. Evaluation takes $O(\log n)$ integer operations. The maximizing trees are exactly the recursively balanced ones. [Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

The correction satisfies $\liminf D(n)/n^2=0$ and $\limsup D(n)/n^2=24/5$. It vanishes on powers of two. At the orders $1,5,21,85,\ldots$, whose binary digits alternate, it equals $24n(n-1)/5$. Accordingly the largest quadratic loss from the quartic polynomial divided by $168$ has asymptotic coefficient $1/35$.

Coronado et al. proved the maximizer characterization in 2019. Coronado, Mir and Rosselló gave an explicit binary-expansion formula in 2022. This draft uses a four-piece exchange and a single odd-order correction to obtain the nonrecursive formula and its sharp fluctuation. [Rooted quartet index](https://doi.org/10.1007/s00285-019-01377-w) · [Published explicit solution](https://doi.org/10.1371/journal.pone.0274448)

## Reproduction

From this directory, run

~~~sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetMaximum/comparator.json
~~~

The package uses Lean and Mathlib 4.37.0-rc1. The [Palomar files](lean/palomar/QuartetMaximum) include the Mathlib-only challenge, the solution, the manifest and the metadata. The theorem names and the mathematical representations appear in the [proof correspondence](docs/REPORT.md).

The independent program enumerates literal four-leaf samples on all unlabelled shapes through 12 leaves, checks the formula against the recurrence through order 20,000 and checks 301 terms of each subsequence.
