# Exact small multilocus coalescent quantities and a strict spatial Markov gap

For two sampled sequences at three loci, the probability of one merger resolving all three loci is strictly greater in the exact coalescent than in the spatial Markov model built from its adjacent pair laws when both interval rates are positive. The probabilities agree when either rate is zero. The manuscript gives the mixed height moment at three loci with equal interval rates and the two-locus covariance for three sampled sequences.

The model uses a constant population size, pair merger rate one, and per-lineage interval recombination rates in units of \(2N\) generations. Its lineage states carry locus memberships and its outputs concern heights and resolution events. The state spaces grow quickly with sample size and number of loci.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact reference check](checks/verify.py), [independent check](checks/independent.py), [bivariate coefficients](checks/diagonal-polynomials.json), and [recorded output](checks/results.json)
- [Lean claim map](docs/CLAIM_MAP.md), [standalone source archive](palomar-source.zip), and [SHA-256](palomar-source.zip.sha256)

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/independent.py
python3 -B checks/verify.py --rates 1 2
python3 -B checks/verify.py --sample 3 --rates 1 --powers 1 1
python3 -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/LocusHeights/comparator.json
```

The rate query returns first-resolution probabilities indexed by locus masks. The powers query returns the raw product moment. For the three-sample covariance, subtract \(16/9\).
