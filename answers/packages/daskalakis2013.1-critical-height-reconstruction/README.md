# Polynomial-length reconstruction with critical indels

**Question:** `daskalakis2013.1` (Daskalakis–Roch, 2013, Section 6).

The draft proves polynomial sequence-length reconstruction of the **unrooted topology** for arbitrary-height bounded-edge trees when insertion and deletion rates agree on every edge. Rates may vary between edges. The model is an unconditioned continuous-time process and may include an immortal insertion source. No molecular clock, branch discretization, or Kesten–Stigum upper bound is imposed.

The result covers independent site substitutions with a known common contrast under a fixed finite-state stationary model, including fixed known GTR and fair binary substitutions.

## Quantitative result

For `n` leaves, accumulated root-path indel intensity at most `D ≥ 1`, absolute correlation tolerance `ε`, and failure probability `δ`, choose

```
B = ceil(16 C n² / (δ ε²))
L = ceil(2²¹ n² B² D / (δ ε²))
K = 8 B L
```

Here `C = max(3, Eπ[w⁴])`; `C = 3` in the binary case. The estimator reads only the first `2BL` sites of each leaf. With probability at least `1−δ`, every required prefix exists and all pairwise exponential distances are approximated within `ε`. The root-prefix requirement is

**`K = O_C(n⁸ D δ⁻⁴ ε⁻⁸)`.**

Combining this with the published reconstruction theorem for distorted distances gives polynomial root length on arbitrary-height trees with edge weights in a fixed interval `[f,g]`. The bound counts arithmetic operations for a fixed contrast.

## Relation to earlier work

Daskalakis–Roch supply the block-contrast method and its conditional fourth-moment analysis. The new argument uses critical prefix second moments to control the relevant boundaries on arbitrary-height trees, including a leaf-prefix availability bound. It estimates all correlations in **absolute** error; distant pairs need not have accurate logarithmic distances. The distorted-metric algorithm of Daskalakis, Mossel and Roch then assembles the tree.

Andoni–Braverman–Hassidim already give general-tree guarantees in a different, length-conditioned model with vanishing indel probabilities. Ganesh–Zhang give much shorter sequences under depth and rate restrictions.

## Paper and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies the finite stationary Markov and product laws, block means and second and fourth moments, the estimator on observed tip letters, and the countable-history risk bound. The final certificate takes the centered history moment bounds, the deterministic homology sandwich, and the pairwise state projection as premises. The manuscript gives the continuous-time prefix calculation and the model-level projection argument, then applies the published distorted-metric reconstruction theorem.

```sh
cd lean
lake build
```

[Marking laws](lean/CriticalHeight/TensorDefs.lean) · [Countable probability](lean/CriticalHeight/DiscreteProbability.lean) · [Final certificate](lean/CriticalHeight/ModelCertificate.lean) · [Palomar metadata](lean/palomar/CriticalHeight/formalization.yaml) · [Standalone archive](submission.zip)

## Reference calculator

`checks/estimate.py` computes fixed-block correlations exactly for a rational contrast. Give it a JSON map of taxon names to strings and, optionally, a JSON contrast map through `--weights`.

```sh
python checks/estimate.py sequences.json --blocks 3 --length 20
```

The calculator returns correlations. The topology guarantee uses the separate algorithm of Daskalakis, Mossel and Roch. Unequal indel rates and an unknown substitution contrast lie beyond this result.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex contributed the arguments, implementation and Lean formalization. [Apache-2.0](LICENSE)
