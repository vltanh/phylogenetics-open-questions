# Protein quartet replay

[Nute, Saleh and Warnow](https://doi.org/10.1093/sysbio/syy068) ask for selection and heterotachy experiments. Their [supplement](https://doi.org/10.5061/dryad.8k821ds) reports a substitution matrix comparison. The experiments use the fitness adjustment of [Wang, Susko and Roger](https://doi.org/10.1093/molbev/msu044) with a symmetric amino-acid background. The primary measurements compare the homogeneous fits using residue-weighted decoding across the generating conditions. The refits and the direct comparison of independent and shared signs are supplementary contrasts.

## Replay without inference

From the package root, run the following with Python 3.10 or later. The numerical checks use the standard library. Keep Python assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/replay.py --jobs 4
python3 -B checks/analyze.py
```

[draws.zip](../checks/draws.zip) stores one record for each replicate and treatment, keyed by the zero-based replicate and regime. Split the bytes at NUL. The first fields are the SHA-256 hex digests of the raw alignment streams in chain order and the initial log likelihoods in chain order. The next field is the truth mask, followed by the retained masks in chain and iteration order and the decoder masks in `NAMES` order in [replay.py](../checks/replay.py). A byte encodes a column, with low bits for A, B, C and D in that order. Only occupied leaf columns remain. The raw digests allow byte comparisons when the original streams are available.

The replay regenerates the input strings and truth, checks each recorded initial likelihood to absolute tolerance $10^{-8}$ using [independent summation](../checks/likelihood.py), verifies complete emissions and optimality in the sampled graph, then reproduces [scores.tsv](../checks/scores.tsv). The score columns are integer weights before division by sample size. `pool` uses both chains. `pair` weights a column of width $k$ by $k(k-1)/2$ times its whole-column frequency. `chain0` and `chain1` are separate fits to the same input. `early` and `late` use disjoint portions of each chain. `draw_error` is the mean of the per-draw pair errors. `matched` fits the generating strong preference model. `fitplus` and `fitminus` fit the respective independent parity mixtures.

## Reproduce from simulation

Use the Linux x86-64 BAli-Phy 4.3 release (commit `80b0402eed0157f31ecb57e0efc34c03ed83050c`). Put `bali-phy` and `alignment-max` on PATH. Pick fresh output directories for a new run. Use fewer simultaneous jobs on a memory-constrained machine.

```sh
python3 -B checks/simulate.py runs --jobs 4
python3 -B checks/fit.py runs --jobs 4
python3 -B checks/branch.py runs --jobs 4
python3 -B checks/replay.py --source runs --out rebuilt --jobs 4
python3 -B checks/analyze.py rebuilt/scores.tsv
cmp checks/draws.zip rebuilt/draws.zip
cmp checks/scores.tsv rebuilt/scores.tsv
```

The [simulation](../checks/simulate.py) sets all seeds and uses separate directories for the individual chains. The [profile fit](../checks/fit.py) integrates over the uniformly weighted preferred letters. The [branch fit](../checks/branch.py) specializes the model function in the generated 4.3 Haskell analysis, selecting branch classes by tagged tree edges. Its `Main.hs` comes from the corresponding homogeneous fit. The homogeneous and corresponding refit reuse a chain seed. Random-number consumption can differ between models. A different platform, software build or compression implementation may change byte comparisons.

The [decoder](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/tools/alignment-max.cc#L538-L557) offers residue and pair weights. The [fitness calculation](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/builtins/SModel.cc#L1312-L1361) uses relative fixation rates, the [branch model](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/haskell/SModel/BranchModel.hs) selects transition matrices by edge and the [profile model](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/haskell/SModel/MutSel.hs) adjusts equilibrium frequencies. The tree and substitution parameters are supplied, while the RS07 gap parameters are estimated. The measurements refer to fixed runs on synthetic data.
