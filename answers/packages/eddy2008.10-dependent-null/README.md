# Certified Forward-score tails under dependent nulls

This package answers `eddy2008.10` with an explicit switching, copying background for unrelated sequences and a finite-sample method for calibrating Forward scores. The [paper](docs/paper.pdf) also gives a parameter-free conditional test for arbitrary mixtures of homogeneous Markov chains of a fixed order. [Eddy 2008, Discussion pp. 12–13](https://doi.org/10.1371/journal.pcbi.1000069)

The calculator sums exact null masses and certifies whether an entire prefix's completions are inside or outside the score tail. At any prefix budget it reports lower and upper bounds on the inclusive p-value. The upper bound is itself conservative under the stated null. Unrestricted evaluation produces the exact tail. The optional e-value is a normalized conditional likelihood ratio.

## Run

Python 3.10 or later is sufficient. These commands use the example switching background and a local profile for the motif `CAA`.

```sh
python checks/calibrate.py CAACCAAC --motif CAA --alphabet AC --null checks/background.json --tight
python checks/calibrate.py CAACCAAC --motif CAA --alphabet AC --null checks/background.json --unconditioned --budget 50
python checks/calibrate.py CAACCAAC --motif CAA --alphabet AC --order 1 --budget 10 --e-value
python checks/verify.py
```

- The default conditioning preserves the first `--order` residues and all transition counts of that order. Order zero conditions on composition. An order at least the word length makes the type a singleton. Without `--null` it assigns uniform weights within that type.
- With `--null`, the configured model weights each target. `--unconditioned` calibrates at the fixed observed length without conditioning on transition counts. With no explicit null it uses the uniform law over all words on the profile alphabet.
- The example null declares initial regime probabilities, a transition matrix, a residue composition and a copy probability per regime. A copying probability controls reuse of the previously emitted residue. With `--alternative` or `--null`, a general weighted automaton can also be supplied as JSON with `initial`, `terminal` and `matrices` keyed by single residue. Probability values can be integers, exact decimals, or rational strings.
- `--budget` limits the number of expanded prefixes. `--tight` precomputes more restrictive suffix envelopes. Weighted null type masses, type-specific envelopes and `--e-value` can require large count-state tables independently of the prefix budget. Fully resolving a diffuse tail can take exponential time.

The exact conditional guarantees apply to the stated null class with a fixed scoring model, or to a specified null fitted independently of the target. This is a reference implementation for supplied automata and modest examples. Coefficients have not been fitted to a protein database, and the package does not replace HMMER's calibration or file format.

The [Lean draft](lean/DependentNull/Main.lean) has eleven unfinished proofs. The standalone archive includes the paper, examples, checks and pinned Palomar sources. Lean compilation and Comparator were deferred.

Sean R. Eddy posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical result, implementation, checks and Lean statements.
