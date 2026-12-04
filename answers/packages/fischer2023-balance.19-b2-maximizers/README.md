# Counting the rooted tree shapes of maximum B₂ entropy

**Claimed** for both parts of `fischer2023-balance.19`. For unrestricted degrees, the maximizing shapes coincide with the unit-leaf “orderless same-trees” that Gus Wiseman counted in 2017. His divisor recurrence therefore answers the survey's first question. The paper refines the count by height and proves that every height from one through the number of prime factors of the leaf count, counted with multiplicity, occurs when there is more than one leaf. [A289079](https://oeis.org/A289079) · [Survey, Chapter 11, p. 121](https://doi.org/10.1007/978-3-031-39800-1_11)

For binary trees, the paper gives a nonrecursive finite sum using the positions where marked leaves in a perfect tree first separate. This is the same binary enumeration as the Sackin-minimum problem. The full proof is included here. [Companion PR #602](https://github.com/vltanh/phylogenetics-open-questions/pull/602) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## Evaluate the counts

```sh
python3 -c 'from checks.counts import arbitrary, binary; print(arbitrary(12), binary(1027))'
```

This prints `13 45`. The optional `height` argument to `arbitrary` gives a maximum height in edges.

## Lean and Palomar

Lean proves that the leaf probabilities sum to one and that entropy attains its upper bound exactly for the unit-leaf orderless same-trees. It also verifies the complete attainable-height interval, the height and leaf count of the levelwise construction, and uniqueness for a single leaf or a prime leaf count. The manuscript proves the divisor and bounded-height counting recurrences and gives the binary matrix-orbit formula shared with the Sackin package.

```sh
cd lean
lake build
```

[Entropy](lean/B2Max/Entropy.lean) · [Heights and uniqueness](lean/B2Max/Heights.lean) · [Palomar metadata](lean/palomar/B2Max/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI Codex contributed the proofs, evaluator and Lean formalization. [Apache-2.0](LICENSE)
