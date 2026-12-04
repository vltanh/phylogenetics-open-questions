# Sackin asymptotics for finite-type and direct-children speciation models

This package addresses `bauman2026-expected.2`. It studies two forward speciation rules beyond the source's conserved daughter split.

- A finite-type model allows arbitrary joint daughter types and positive type-dependent rates. The paper gives an exact count-state recurrence, a Perron coefficient for the leading fixed-size Sackin law, and an almost sure centered per-leaf limit. The leading coefficient is at least the Yule coefficient of 2, with equality precisely for equal rates under irreducibility.
- A separate direct-children-only reset model gives a two-state expectation recurrence and a convergent series for the order-$n$ correction to the Yule mean.

The [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [source audit](SOURCE_AUDIT.md), [exact recurrences](checks/solve.py) and [their checks](checks/verify.py) are included. The [Lean definitions](lean/MultitypeSackin/Defs.lean) and [draft theorems](lean/MultitypeSackin/Main.lean) have five unfinished proofs. The [standalone Palomar source archive](submission/palomar-submission.tar.gz) pins the toolchain and dependencies, with a [checksum](submission/SHA256SUMS). Lean elaboration and Comparator execution were deferred.

Run `python checks/solve.py model.json 20` to print exact expected Sackin scores through 20 leaves. Rational rates and probabilities may be JSON strings. A typed example is

```json
{"rates":[1,4],"daughters":[[[0,1,1]],[[0,1,1]]],"start":0}
```

The DCO model uses `{"dco_rates":["1/2",3]}`. The checker replays 380 exact count-state comparisons against explicit typed histories, 36 direct-children reset comparisons with four tail-bracket checks, and the two-type Perron calculation of $9/4$.
