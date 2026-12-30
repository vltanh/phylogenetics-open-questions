# Verification

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
sha256sum -c palomar-source.sha256
```

The checks cover the root brackets, zero-root convention, global sample log bound, paired Gaussian replay, and exact rational moments of the three-page exponential example. The paired estimator averages individually clipped multiplier errors for its bias estimate and retains the raw draws for interval quantiles. [Recorded output](checks/results.json)

[Lean proofs](lean/UnstickingBootstrap/Proofs.lean) verify the sample log bound, the logarithmic upcrossing envelope, the score derivative given the root derivative, finite maximum stability and active-page selection, mean algebra, probability clipping, and the exact exponential constants with strict improvement. The manuscript supplies the random-walk estimate, empirical root expansion, stochastic limit theorems, moment convergence, and coverage argument.
