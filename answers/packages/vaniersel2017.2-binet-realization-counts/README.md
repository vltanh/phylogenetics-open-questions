# Structural decompositions for binary level-1 binet realizations

The structural results give inverse parallel and serial decompositions of the root-component grammar, identify the parallel components of the binet relation, and preserve the full pair signature under serial decoding. They also give explicit insertion positions with deletion recovery and a finite recurrence for concrete decorated bracketings.

The prescribed-profile network count remains open. It requires a bijection from the networks to independently chosen decorations in the profile decomposition, and surjective deletion on the canonical assemblies.

[Structural paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Proposed counting and sampling arguments](docs/research-notes.pdf)

## Lean

Lean verifies the structural results on the stated grammar and pair relation. The interpretation of that grammar as simple level-1 networks is from the cited graph literature.

```sh
cd lean
lake build
```

[Lean results](lean/BinetCounts/Main.lean) · [Palomar metadata](lean/palomar/BinetCounts/formalization.yaml) · [Standalone archive](submission.zip)

## Experimental counter

```sh
python3 solver.py examples/one-reticulation.json --samples 2 --seed 17
```

The program implements the proposed counting and sampling recurrences. For the example it returns 24 candidate realizations and two sample networks. Its general count and sampling guarantees depend on the unresolved bijection and deletion steps.

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
