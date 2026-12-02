# Exact natural affine gap costs in k-group A* alignment

Research draft for [`ikeda1999.2`](../../../questions/ikeda1999.2.json).
Section 5.3, p. 367 of Ikeda and Imai asks to extend their fixed-profile
A* from linear to affine gaps. The solver optimizes the weighted sum
of projected affine pair costs for the supplied grouping. It retains
the incoming gap direction across double gaps and supports either of
the original preprocessing strategies as conditioned suffix bounds.

The number of reachable histories at each fixed profile coordinate
is exactly a multivariate Delannoy number based on the live last
columns. The optional dominance rule uses a coordinate-only
longest-path calculation for each pair of profiles. It gives the
exact worst-case suffix difference for two profiles and a safe margin
for any number of groups.

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact A* program](checks/solver.py), [independent checker](checks/verify.py),
  and [recorded replay](checks/results.json).
- [Draft Lean statements](lean/GroupAffine/Main.lean) with eleven explicit
  unfinished proofs and no added axioms. The statements cover natural
  scoring, the exact reachable history set, conditioned profile
  bounds, first-column differences, and dominance.
- [Standalone Palomar source archive](palomar-source.zip). Lean
  `v4.37.0-rc1` and Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned.
  Lean and Comparator compilation were deferred.

Use Python 3 and its standard library from this package directory.

```sh
python3 -B checks/solver.py checks/profiles.json --heuristic group --dominance
python3 -B checks/verify.py
```

Give each fixed profile as a list of rows with equal lengths and
`-` for a gap. Remove columns consisting entirely of gaps from
each input profile. The output preserves the columns of each
input profile and reports the cross-group score, which omits
the fixed within-group contribution. Use `--match`, `--mismatch`,
`--extension` and `--opening` to set the CLI score. The Python
interface also accepts nonnegative cross-group row-pair weights.

The exact optimization guarantee applies to one supplied partition.
The wall-clock slowdown on the historical protein dataset is
untested. Search counts in the example exclude work in the suffix
tables. The manuscript credits Zhou and Hansen's earlier quasi-natural
k-group A*, Kececioglu and Starrett's exact two-profile shape algorithm
and the catalogue's exact free-row history results for `kobayashi1998.1`.

Ikeda and Imai proposed the question and group search. The-Anh Vu-Le
directed the work. OpenAI Codex derived the fixed-coordinate history
count, conditioned group bound and suffix-aware dominance rule, and
prepared the solver, checker, paper and Lean draft.
