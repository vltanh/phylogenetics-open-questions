# Noisy parity and the distance to three-state Markov trees

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Checks](check.py) · [Lean statements](lean/palomar/ParityTree/Solution.lean)

Let a noisy parity label on independent fair bits use at least two inputs and flip with probability $0\le\alpha\le 1/2$. Every Markov tree with at most three hidden states per vertex has full $\ell_1$ distance at least $\sqrt{2-2\alpha}-1$ from the joint law, regardless of topology. A star attains the bound for two selected inputs. For $\alpha<1/2$ the minimum hidden alphabet size for exact realization is four.

At flip probability $1/50$ the minimum error for two selected inputs is $2/5$ in full $\ell_1$ distance, or $1/5$ in total variation defined by a supremum over events.

[Mossel and Roch](https://arxiv.org/pdf/cs/0502076#page=7) use the four-state law in a conditional hardness argument. [Seigal and Montúfar](https://seigal.github.io/seigal2018mixtures.pdf) characterize the binary mixture model by inequalities on square faces. The distance bound follows by controlling the loss from each pair of even cells on a face. A minimizing table changes one face into a product. The [learning question](../cryan1998.1-pac-learning/README.md) remains open for unrestricted ternary trees.

## Checks

Run from the package directory using Python 3.10 or later with assertions enabled.

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The checks enumerate short state trajectories, test the evaluator at ties, inspect product mixtures with rational parameters and compare extremal tables before and after lifting to balanced blocks. The [independent challenge](lean/palomar/ParityTree/Challenge.lean) contains statement placeholders. The audit applies to the library and solution. See the [comparator configuration](lean/palomar/ParityTree/comparator.json).

## Formal scope

Lean verifies the four-state update on a list of membership and fresh bits and the clean prediction bound for a joint evaluator on any finite input domain. The realization by a tree, the cost of pruning, the computational assumption and the published positive PAC learner lie outside these targets. Lean proves the exact full L¹ minimum for mixtures of at most three products on the binary cube and on finite blocks with balanced Boolean maps and nonnegative base weights. The lower bound uses a normalized competitor in product form. The paper derives the block hypotheses by conditioning at the median vertex of a tree, identifies the parity law and realizes the attaining star for two selected inputs.

| Declaration in `ParityTreeChallenge` | Manuscript |
|---|---|
| `chain_output` | Section 1, four-state update and emissions |
| `predictor` | Section 1, inequality (1) |
| `clean_risk` | Section 1, clean error guarantee |
| `face_test` | Lemma 2, odd and even products on a face |
| `cube_bound` | Theorem 1, quadratic inequality |
| `projected_bound` | Theorem 3, contraction under projection |
| `near_three` | Theorem 1, product decomposition |
| `near_total` | Theorem 1, normalization |
| `near_error` | Theorem 1, distance of the witness |
| `sharp` | Theorem 1, exact minimum |
| `project_three` | Theorem 3, projection of a product mixture |
| `project_target` | Theorem 3, projection of the balanced target |
| `branch_bound` | Theorem 3, lower bound |
| `lift_error` | Theorem 3, distance under lifting |
| `branch_attain` | Theorem 3, attaining block mixture |
