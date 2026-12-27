# Sackin asymptotics for finite-type and direct-children speciation models

This package addresses `bauman2026-expected.2`. It studies two forward speciation rules beyond the source's conserved daughter split.

- A finite-type model allows arbitrary joint daughter types and positive type-dependent rates. The paper gives an exact count-state recurrence, a Perron coefficient for the leading fixed-size Sackin law, and an almost sure centered per-leaf limit. The leading coefficient is at least the Yule coefficient of 2, with equality precisely for equal rates under irreducibility.
- A separate direct-children-only reset model gives a two-state expectation recurrence and a convergent series for the order-$n$ correction to the Yule mean.

The [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [source audit](SOURCE_AUDIT.md), [exact recurrences](checks/solve.py), and [their checks](checks/verify.py) accompany the results. The [Lean proofs](lean/MultitypeSackin/Main.lean) verify the finite Perron inequality and equality criterion, the per-type depth update, the normalized reset step, and its finite sum. The count-state expectation, stochastic fixed-size limits, and convergence and remainder of the infinite reset correction are manuscript results. The [standalone archive](submission/palomar-submission.tar.gz) includes the pinned Lean and Comparator configuration and a [checksum](submission/SHA256SUMS).

Run `python checks/solve.py model.json 20` to print exact expected Sackin scores through 20 leaves. Rational rates and probabilities may be JSON strings. A typed example is

```json
{"rates":[1,4],"daughters":[[[0,1,1]],[[0,1,1]]],"start":0}
```

The DCO model uses `{"dco_rates":["1/2",3]}`. Run `python checks/verify.py` to compare the recurrences with explicit typed histories and reset-model histories, check correction brackets, and evaluate the two-type Perron coefficient.
