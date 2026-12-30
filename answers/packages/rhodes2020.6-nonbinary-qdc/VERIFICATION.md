# Verification

[The proof map](docs/FORMALIZATION.md) identifies the Lean declarations
for each labelled statement in the [paper](docs/paper.tex). The
finite weighted union argument accepts arbitrary coordinate budgets.
The separate sampling proof derives its budget using the Mathlib
sub-Gaussian bound for independent observations in the unit interval.
Only the major coordinate needs a lower tail. The other coordinates
need upper tails. Dependence between coordinates and quartets is allowed.

The MSC quartet law, the graph reconstruction theorem, conditioning
on a genealogy-independent omission pattern, the almost-sure limit
argument and the numerical routines are outside the Lean proofs.

[The tree checks](checks/verify.py) enumerate unrooted trees through
seven leaves by binary insertion and internal contractions. They compare
the pair count metric with the direct edge weights, reconstruct splits
and test the sharp boundary with rational frequencies.
[The sampling checks](checks/sampling.py) compare rational upper radii
with high-precision logarithms and test strict ties, known bias,
omissions, conflicts, repeated labels and string-valued taxa.
