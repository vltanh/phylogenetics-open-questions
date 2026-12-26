# Certified Forward-score tails under dependent nulls

A switching, copying word model represents composition tracts and repeated symbols. The calculator bounds the inclusive Forward likelihood-ratio tail under a supplied word law or a homogeneous Markov mixture conditioned on its initial context and transition counts. The upper endpoint is conservative at any prefix budget under the stated null. Complete traversal gives the exact tail. The optional e-value is a normalized conditional likelihood ratio.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source scope](docs/SOURCES.md).
- [Reference calculator](checks/calibrate.py), [exact checks](checks/verify.py), and [independent synthetic checks](checks/independent.py).
- [Lean scope and replay](docs/FORMALIZATION.md) and [standalone archive](submission/palomar-submission.tar.gz).

Run these commands from the package directory.

```sh
python3 checks/calibrate.py CAACCAAC --motif CAA --alphabet AC --null checks/background.json --tight
python3 checks/calibrate.py CAACCAAC --motif CAA --alphabet AC --null checks/background.json --unconditioned --budget 50
python3 checks/calibrate.py CAACCAAC --motif CAA --alphabet AC --order 1 --budget 10 --e-value
python3 checks/verify.py
python3 checks/independent.py
```

- The default conditions on the first `--order` symbols and all transition counts of that order. Order zero fixes composition. An order at least as large as the word length gives a singleton type. With `--unconditioned` the test conditions only on length.
- Without `--null` the reference law is uniform in the chosen class. A supplied null may specify normalized switching and copying parameters or a nonnegative weighted automaton. A supplied alternative uses `initial`, `terminal`, and `matrices` keyed by single symbols. Custom automata use case-sensitive symbols.
- The budget limits prefix expansions. With weighted type masses, tight envelopes or e-values, the suffix tables can require substantial work independently of that budget. Complete tail traversal can take exponential time.

The specified-null guarantee requires the actual conditional target law to match the supplied null. The composite guarantee applies to fixed-order homogeneous Markov laws and their mixtures. The manuscript concerns fixed scoring automata and synthetic examples, with empirical model fit and native HMMER integration left open.
