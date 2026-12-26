# Sound Colless-like indices from prime codes and algebraic weights

The paper gives two sound families of degree weights for arbitrary rooted nonunary trees. The prime-log family compares subtree sizes using exact integers. The other family uses bounded algebraic weights given by successive roots of a prime. A reciprocal-sum obstruction also excludes positive exponential bases with a rational positive integral power.

Mir, Rotger and Rosselló’s published transcendental families already supply further weights for the original question. [Published result](https://doi.org/10.1371/journal.pone.0203401)

## Test whether the prime-log index vanishes

    python3 checks/prime_code.py

Provide a JSON tree on standard input. A leaf is an empty list. An internal node is a list of two or more children. The input [[],[]] gives code 3 and a zero index.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies both soundness theorems, the integer code and its gap bound, and the growth conditions for the published comb theorem. The manuscript proves the reciprocal-sum collision and invokes the published comb theorem.

    cd lean
    lake build

[Prime-log results](lean/CollessWeights/Results.lean) · [Algebraic weights](lean/CollessWeights/Algebraic.lean) · [Palomar metadata](lean/palomar/CollessWeights/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
