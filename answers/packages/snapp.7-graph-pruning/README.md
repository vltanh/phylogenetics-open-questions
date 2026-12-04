# Pruning ancestry graphs for structured biallelic diffusion likelihoods

This is a partial answer to `snapp.7`. The method evaluates a finite-sites biallelic sample likelihood for a specified schedule with recurrent mutation, population-specific drift, directional selection, continuous migration, and demographic pulses. It simulates untyped ancestry graphs and sums their allele assignments by conditioning on the ends of selected graph edges and pruning the resulting forest. The same calculation gives a nonnegative, unbiased estimator for a polymorphism-ascertained site.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](graph_pruning.py), [two-deme configuration](examples/two-demes.json), and [recorded checks](checks/results.json)
- [Lean algebra and graph definitions](lean/GraphPruning/Defs.lean) and [draft claims](lean/GraphPruning/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run using Python 3.11 or later with no third-party dependencies.

```sh
python3 graph_pruning.py examples/two-demes.json --seed 42 --graphs 2000
python3 graph_pruning.py examples/two-demes.json --seed 42 --graphs 2000 --polymorphic
python3 checks/verify.py
```

The configuration lists epochs from younger to older. Each entry in `migration` gives a backward move as `[younger_population, source_of_immigrant_alleles, rate]`. Each `pulse` lists older sources and weights for the named younger population. The inputs `mutation` are `[rate_0_to_1, rate_1_to_0]`, and `drift` is a within-population pair coalescence rate. `root` specifies the oldest allele frequencies. The present sample pattern uses the population order in `samples`. Multiply the reported labelled likelihood by the product of binomial coefficients to obtain a count likelihood.

The standalone driver uses an explicit finite rejection budget by default. Use `--max-attempts 0` for the uncapped polymorphism estimator when the retention probability is positive. The estimator is unbiased under the ideal exact graph law and exact arithmetic. The reference driver uses floating-point simulation and arithmetic.

The polynomial coalescence, selection, mutation, migration, and pulse identities, the fixed-graph forest calculation, the Yule exponential moment, and the finite-support ascertainment identity have Lean statements. The manuscript proves the continuous-time and epoch-composition arguments. Seven Lean theorem bodies are unfinished. Lean and Comparator compilation were deferred.

David Bryant, Remco Bouckaert, Joseph Felsenstein, Noah A. Rosenberg, and Arindam RoyChoudhury posed the question. The-Anh Vu-Le directed the draft with OpenAI Codex assistance.
