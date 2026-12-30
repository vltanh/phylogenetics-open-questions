# Root split calculation

Theorems 5 and 6 of the [paper](paper.pdf) apply to a rooted binary tree with child sizes i and j, common flip probability p and root probability α for zero. `src/prior_accuracy.py` offers `prior_accuracy(tree, p, alpha)` for the full shape and `split_accuracy(i, j, p, alpha)` for the child sizes alone.

The gap between root-conditioned costs lies between −2 and 2. For a leaf, the signs in `histogram` encode admissible observed states. At a fork, the positive-gap weight is the singleton Fitch weight. The magnitude-two positive gap uses the product of the child singleton weights. The negative gaps have identical weights by complementation.

For n at least four, the singleton child minimizes success. A child with two leaves maximizes it. The accuracies differ precisely when 0 < p < 1/2 and max(α,1−α) > 1−p. Corollary 7 bounds the absolute gain over the uniform prior by 4/√n.
