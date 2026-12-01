# Exact conditional probabilities for Ewens's sample information statistic

**Claimed** for `ewens1972.1`. Given the observed number of classes, the sample entropy has a finite exact distribution indexed by the integer product of each class size raised to itself. The package computes its atoms and both inclusive tails using rational arithmetic. At 6 gene copies in classes of sizes 2 and 4, the observed entropy has mass 45/137, lower tail 117/137 and upper tail 65/137. [Draft paper](docs/paper.pdf) · [TeX source](docs/paper.tex)

Ewens gave the exact conditional law of the counts in equation (30) and an approximate beta calibration for their information statistic. His p. 103 asks for an exact test. Watterson's 1978 test uses homozygosity. Slatkin's probability-ordered test and its 1996 correction provide exact tests of a different statistic. The entropy-specific contribution here is the pair of exact recursions for integer products and floor thresholds, including ties across different unordered profiles. [Ewens (1972)](https://doi.org/10.1016/0040-5809(72)90035-4) · [Watterson (1978)](https://doi.org/10.1093/genetics/88.2.405) · [Slatkin (1994)](https://doi.org/10.1017/S0016672300032560) · [1996 correction](https://doi.org/10.1017/S0016672300034236)

## Verification

The Lean proofs cover all six numbered results in the paper. The audit checks the solution's dependencies against the standard Lean axioms. The Python check independently enumerates unordered profiles and tests all atoms and both tails through 20 observations. The integer key can reach nⁿ, so the state bounds can grow faster than any polynomial in sample size. [Lean source](lean/EwensEntropy) · [Exact implementation](checks/entropy.py)

```sh
python3 checks/entropy.py 2 4
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/EwensEntropy/comparator.json
```

For a Palomar submission the project path is `lean`, the comparator path is `lean/palomar/EwensEntropy/comparator.json`, and the metadata path is `lean/palomar/EwensEntropy/formalization.yaml`. [Metadata](lean/palomar/EwensEntropy/formalization.yaml) · [Credits](docs/CREDITS.md) · [License](LICENSE)
