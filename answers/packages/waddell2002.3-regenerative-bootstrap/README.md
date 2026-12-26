# An exact bootstrap chain with continuous phylogenetic branch lengths

**Question** `waddell2002.3` · **Outcome** Partial original result

Waddell, Kishino and Ota suggest resampling sites during one chain so its successive parts analyze independent bootstraps. For equal-input substitution models, including JC69 and CFN, the draft gives an exact update that changes the empirical site multiset, retains a reusable likelihood cache, and redraws the topology and all continuous edge fidelities from the exact posterior. Every completed epoch starts in equilibrium for its own bootstrap. Optional within-epoch posterior transitions can start from that exact draw. [Original §3.3, pp. 87–89](https://doi.org/10.11234/gi1990.13.82)

The likelihood coefficients sum over branch copy indicators. Beta priors give a finite mixture of product beta laws, with exact weights for rational inputs. Removing one site takes one triangular division and adding another takes one convolution. Two independent bootstrap multisets of size \(m\) with \(d\) distinct available patterns require at most \(\min(m,\sqrt{m(d-1)/2})\) replacements in expectation. The exact method has exponential dependence on edge count and applies to small candidate tree sets. Other substitution models and the computational cost on large trees remain open.

## Reference calculation

With Python 3.14.10 and its standard library, run the exact support calculator and checks.

```sh
python -B verification/bootstrap.py verification/quartet.json --epochs 4 --seed 175
python -B verification/verify.py
```

The JSON specifies one alphabet frequency vector, aligned leaf-state vectors, and candidate trees with ordered leaf labels, edge lists and positive beta shapes. Each candidate can include a positive prior weight. The calculator emits rational **conditional topology probabilities** per epoch. The first example epoch gives \(69937349/139383467\) for split 12|34. `--size` sets the bootstrap length independently of the input alignment size.

Checks compare 18 likelihoods against direct ancestral-state sums, 114 marginal likelihoods and branch-moment integrals against a signed-monomial calculation, 90 updated products against full rebuilds, and 12 bootstrap-distance moments against exact enumeration. A separate Codex agent reviewed the mathematical argument.

## Artifacts and sources

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Draft Lean](lean/BranchBootstrap/Main.lean) and [Palomar manifest](lean/palomar/BranchBootstrap/formalization.yaml)
- [Standalone source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Lean pins v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All nine theorem proofs are unfinished. Lean and Comparator compilation were deferred.

The all-state PR search found no earlier package for this ID. PR #1085 targets fixed cached site likelihoods and RELL support. Huggins and Miller average separately normalized bootstrap posteriors and describe warm starts for shorter bootstrap runs. Sainudiin and York give a certified rejection sampler for one small fixed-data posterior. The present method integrates free branch parameters and reuses the likelihood representation across exact independent redraws. [PR #1085](https://github.com/vltanh/phylogenetics-open-questions/pull/1085) · [BayesBag parameter inference](https://doi.org/10.1214/24-EJS2237) · [Exact rejection sampling](https://doi.org/10.1186/1748-7188-4-1)

Peter J. Waddell, Hirohisa Kishino and Rissa Ota formulated the question. The-Anh Vu-Le directed the research. OpenAI Codex developed and independently reviewed the mathematical draft and prepared the checks and Lean statements.
