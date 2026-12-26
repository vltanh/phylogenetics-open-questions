# The finite even-tree conjecture

For every $1\le k\le n$, the even rooted binary tree $E_n$ maximizes the number of leaf subsets inducing $E_k$ among all rooted binary trees on $n$ leaves. For $k=5$ equality holds exactly when every subtree with at least five leaves has child sizes differing by at most one. For $k=8$, a root split of four and six can tie the equal split.

The [paper](docs/paper.pdf) and [source](docs/paper.tex) address [the finite even-tree conjecture](../../../questions/czabarka2017.2.json) of [Czabarka, Székely and Wagner](https://doi.org/10.1137/16M1060741). See the [proof outline](docs/paper.md), [growth estimates](docs/RESEARCH.md) and [five-leaf characterization](docs/all-size-theorem.md).

## Formal statement

The theorem finite_even_subsets compares the number of k-leaf selections inducing the even pattern in a binary host with that in an even host of the same size. Theorems masks_all, selections_iff and selections_count identify subsets and the recursive count. The theorem even_existence constructs a host at each positive size. The theorem five_optimal_subsets characterizes equality for five leaves. The paper gives the bijection for child swaps.

The [selection model](lean/EvenFive/Selections.lean) represents each leaf occurrence by a Boolean choice. The [pattern induction](lean/EvenFive/Optimum.lean) uses the [interchange inequality](lean/EvenFive/Interchange.lean) and the [growth bound](lean/EvenFive/Growth.lean). See [local verification](SUBMISSION.md) for the comparison configuration and [finite checks](checks/finite-checks.md) for independent tests.

## Reproduction

```sh
python3 checks/verify.py
python3 checks/build_submission.py --check
cd lean
python3 scripts/check_source.py
lake build
lake env lean scripts/Audit.lean
lake comparator palomar/EvenFive/comparator.json
```
