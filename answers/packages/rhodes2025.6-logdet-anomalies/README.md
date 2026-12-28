# Which phylogenetic networks admit logDet anomalies?

[Manuscript](docs/paper.pdf) · [Lean statements](lean/palomar/LogDetAnomalies/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

On a binary ultrametric network displaying $ab\mid c$ but lacking $ac\mid b$, a population logDet reversal $d_{ab}>d_{ac}$ is attainable exactly when a switching routes $a$ through an edge and a compatible switching routes $c$ but not $b$ through it. The switchings must agree at hybrids with compulsory common inheritance. A cubic test decides the criterion. For a fixed triple, some anomaly has positive probability under every full support joint prior precisely when some eligible comparison passes. Its probability is then strictly below one. On a JC three-cycle the exact conditional inheritance interval can approach unit length.

The topology, strictly positive edge lengths, ancestral hazard, common-inheritance probabilities and finite mixture of stationary reversible clocks with a nonzero decay are fixed. Inheritance probabilities and finite positive population hazards vary freely. Full support is on their joint open domain. The distances use expected site frequencies. A numerical prevalence requires a specified prior.

## Test a network

```sh
python3 -B checks/structure.py --search < checks/network.json
python3 -B checks/structure.py < checks/network.json
python3 -B checks/evaluate.py checks/example.json
```

The [network input](checks/network.json) lists parent to child arcs, distinct vertex names as strings, leaf ages zero, and positive integer internal ages measured in units of $\log 2$. The triple is ordered as $a,b,c$. Entries in `common` give probabilities of a shared choice at each hybrid and default to zero. Use rational strings for exact probabilities.

The search follows simultaneous paths in cubic time. Without the flag, the program enumerates switching pairs and returns an exact finite-rate certificate if the test succeeds. Inheritance is the probability of the lexicographically second parent. The [cycle evaluator](checks/evaluate.py) uses floating-point arithmetic and ordinary ages in [its own input format](checks/example.json).

## Scope of verification

Lean verifies the cycle law and thresholds, edge bounds, ranked pointer and search recurrences, route criterion, simultaneous positive modes, nonnegative determinant polynomial comparison, open-set probability tests, joint comparison lemmas and JC slices. The manuscript derives the biological pair law and spectral expansion, interprets paths and runtime, and proves the switching-cube argument, prior construction and integration formula.

Rhodes, Baños, Xu and Ané give the anomaly definition and structural question. Allman, Baños and Rhodes give the population model and the rare-coalescence mechanism on the three-cycle.
