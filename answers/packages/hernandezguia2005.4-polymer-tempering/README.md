# Replica exchange for polymer sequence alignment

The sampler applies parallel tempering to the polymer sum-of-pairs energy, with gap runs measured after pair projection and symmetric split, transfer, and merge moves. Replicas make local updates at fixed temperatures and exchange whole alignments. For two rows, an exact integer energy histogram gives the stationary mean swap acceptance and the shortest admissible ladder on a prescribed grid.

A synthetic two-row PAM250 family has an exponentially small gate from the no-WW register to the register with WW matches, including at infinite temperature. The lower bound starts from independent Gibbs laws restricted to the no-WW basin. It applies even when adjacent exchanges have a constant pointwise acceptance lower bound. Behaviour from a fixed initializer and comparative performance on empirical datasets remain open.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source scope](docs/SOURCES.md).
- [Sampler](checks/temper.py), [exact checks](checks/verify.py), and [independent synthetic checks](checks/independent.py).
- [Lean scope and replay](docs/FORMALIZATION.md) and [standalone archive](submission/palomar-submission.tar.gz).

Run these examples from the package directory. They use artificial strings scored with the embedded PAM250 table.

```sh
python3 checks/temper.py WAA AAW AWA --bases 1,3/4,1/2 --gap 3 --singleton 2 --rounds 60 --steps 20 --workers 2 --seed 17
python3 checks/temper.py WAA AAW --bases 1,19/20,9/10,17/20,4/5 --target 3/5 --rounds 20
python3 checks/verify.py
python3 checks/independent.py
```

List positive rational Boltzmann bases in decreasing order, from hot to cold. A base of one gives the uniform law. For two words, `--target` selects grid rungs by exact mean acceptance. Use `--initial` to supply equal-width gapped rows. Use `--samples` with a new file path to record the cold alignment after each retained round. `--burn-in` discards an initial run segment and `--thin` controls the retention interval. The seeded serial and process-worker runs give the same trajectory.
