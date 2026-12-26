# Complete ancestral reconstruction and prediction of edge changes

[Paper](docs/paper.pdf) | [Question](../../../questions/gascuel2014.2.json) | [Formal coverage](COVERAGE.md)

For a common binary flip probability p and arbitrary root prior, optimal complete reconstruction depends on the root split sizes. Shape affects accuracy for at least four leaves exactly when 0 < p < 1/2 and the larger prior weight exceeds 1−p. The uniform-prior recurrence differs by at most $4/\sqrt n$ from this optimum. For $np^2\to\lambda<\infty$ both converge to $e^{-5\lambda}$. With heterogeneous rational transitions and a fixed alphabet, a deterministic fully polynomial approximation scheme gives relative error guarantees for complete states or a specified edge event.

The complete binary endpoint-change vector is equivalent to the hidden states given observed leaves. For general known finite-state transitions the individual edge calculation uses joint event and transition probabilities. This handles additive edge loss. Joint recovery of a vector of within-edge events and inference with unknown parameters remain outside the result.

## Compute average success

Run from the package directory with rational probabilities.

```python
from fractions import Fraction as Q
from src.prior_accuracy import split_accuracy, tree_accuracy

assert split_accuracy(2, 2, Q(1,5), Q(9,10)) == Q(57344,78125)
P = ((Q(3,4),Q(1,4)), (Q(1,4),Q(3,4)))
K = ((0,Q(1,4)), (Q(1,4),0))
tree = ((P,None),(P,None))
prior = (Q(1,2),Q(1,2))
assert tree_accuracy(tree, prior) == Q(3,4)
event = ((0,), K)
exact = tree_accuracy(tree, prior, event=event)
low = tree_accuracy(tree, prior, event=event, epsilon=Q(1,8))
assert Q(7,8)*exact <= low <= exact
```

A leaf is `None`. A fork stores a transition matrix and a subtree for each child. The tuple `(0,)` selects the left edge at the root. Each entry of `K` is the joint probability of the event and the child state given the parent state. Here it describes endpoint disagreement. Omitting `event` selects complete-state recovery. Omitting `epsilon` gives an exact calculation that may take exponential time.

For a uniform binary root, `python3 src/accuracy.py --help` describes the matrix-power calculator. See [reproduction](docs/verification.md) and the [independent checks](checks/verification-results.json).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
