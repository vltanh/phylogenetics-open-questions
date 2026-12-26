# Unrooted parent enumeration near a common outgroup

Given resolved quartet constraints, the enumerator lists every displaying binary parent once. If \(k\) distinct quartets omit the designated outgroup, the delay through exhaustion is \(2^k\) times a polynomial in the input size. Stopping after the second parent suffices for uniqueness on compatible input.

[Manuscript](docs/paper.pdf) · [Scope and verification](docs/REPORT.md) · [Lean declarations](lean/UniqueSupertree/Main.lean)

```sh
python checks/verify.py
python checks/characterization.py
```

Import `parents(taxa, quartets, anchor)` from [parents.py](checks/parents.py). Supply integer labels and quadruples `(a, b, c, d)` for `ab|cd`. Each output is the rooted tree obtained by deleting the anchor. Attach the anchor to the root to recover the unrooted parent.

The Lean proofs characterize the rooted alternatives for a quartet and count the assignments to exceptional quartets. The manuscript proves feasibility of the oracle and correctness and delay of the enumeration.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```
