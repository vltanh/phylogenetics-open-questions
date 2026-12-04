# Small-prime fingerprints for phylogenetic path-multiplicity distances

The algorithm estimates the multiset μ-distance directly from two networks. Each round samples a prime and independent weights on the target marks, then computes one residue per vertex. The output is a lower bound, with failure probability at most the number of unordered vertex pairs divided by two to the number of rounds. Each round uses one addition per edge and residue sizes logarithmic in the total number of vertices, even when path counts are exponential.

The ordinary mode takes rooted networks on the same labelled leaves. The marked mode supports general finite simple DAGs, including internal or repeated marks. Tripartition distance is outside the result.

## Run the example

```sh
python3 algorithm.py example.json --method modular --error 1e-6 --seed 17
```

The example returns distance 4 with failure bound `33/33554432`. The default integer method uses exact integer weights and may be faster when path counts are small. The seed makes the example reproducible.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the equality between actual path-count hashes and both scalar sweeps, the multiset lower bound and its refinement, the collision and failure bounds, and the explicit prime supply. The Python parser, sorting, random-bit source and sieve have separate implementations.

```sh
cd lean
lake build
```

[Path counts](lean/MuFingerprint/Paths.lean) · [Modular failure bound](lean/MuFingerprint/Modular.lean) · [Prime supply](lean/MuFingerprint/PrimeSupply.lean) · [Palomar metadata](lean/palomar/MuFingerprint/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the mathematical arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
