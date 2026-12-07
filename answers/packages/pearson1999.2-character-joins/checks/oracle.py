"""Exact checks for asymmetric kernels with duplicate edge realizations."""

from collections import Counter
from fractions import Fraction as F

from solver import Characters, GridLikelihood, Parsimony, ranked_joins
from verify import compare_ranked, exact_likelihood, parsimony_oracle, topologies


if __name__ == "__main__":
    chars = Characters.from_rows(("0?1", "?01", "10?", "110"), "01", (1, 0, 2))
    trees = topologies((1, 2, 3))
    reference = (1, (2, 3))
    root = F(2, 5), F(3, 5)
    coarse = ((F(5, 8), F(3, 8)), (F(1, 4), F(3, 4)))
    delta = F(1, 512)
    refined = ((coarse[0][0] + delta, coarse[0][1] - delta),
               (coarse[1][0] - delta, coarse[1][1] + delta))
    fine = (coarse, coarse, refined)
    for reference_tree in (None, reference):
        for width in (1, 4):
            compare_ranked(GridLikelihood(chars, fine, root), trees, reference_tree, width,
                           lambda tree: exact_likelihood(chars, fine, root, tree), Counter())
        compare_ranked(Parsimony(chars), trees, reference_tree, 1,
                       lambda tree: parsimony_oracle(chars, tree), Counter(), prune=True)
        coarse_ranks, _ = ranked_joins(GridLikelihood(chars, (coarse,), root), 4, reference_tree)
        fine_ranks, _ = ranked_joins(GridLikelihood(chars, fine, root), 4, reference_tree)
        assert coarse_ranks.keys() == fine_ranks.keys()
        for distance, coarse_entries in coarse_ranks.items():
            for first, second in zip(coarse_entries, fine_ranks[distance], strict=True):
                assert 0 <= second.value - first.value <= 5 * sum(chars.weights) * delta
    print("Asymmetric grid ranks and duplicate realizations match exhaustive character likelihoods.")
