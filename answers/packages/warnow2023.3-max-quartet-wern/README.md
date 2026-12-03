# Maximizing quartet agreement in WERN level-1 networks

A draft answer to warnow2023.3. For any set of input quartets, a
deterministic polynomial-time fallback returns a valid WERN
level-1 topology with at least 125/243 of the total input weight.
On exact input the original QBTE output can be kept. Exact
optimization is NP-complete in decision form, even for unweighted
quartets sharing one taxon. With a fixed rooted genetic tree,
the best WERN extension is computable exactly in polynomial time.

The [TeX](docs/paper.tex) and [PDF](docs/paper.pdf) use the WERN
three-switch display relation and the original minimum cycle length
of six. Their objective rewards agreements with input quartets.
The approximation factor's optimality remains open.

Run the exact checker at checks/verify.py. It compares graph switches,
the anchored reduction, template counts, relabeling conditional
expectations and the fixed-tree path-packing recurrence.

The [standalone Palomar source archive](submission.zip) contains
the pinned Lean project, Challenge, Solution, Comparator, manuscript
and checks. Eight library proofs remain unfinished. Lean compilation
and Comparator were deferred. See [proof inventory](docs/REPORT.md)
and [credits](docs/CREDITS.md).
