"""Check the published worked example and an independent star capacity oracle."""

from functools import cache
from itertools import combinations
from random import Random

from solve import compile_gene, infer, local_loss
from verify import decomposed_score, source_score


def subsets(elements):
    labels = sorted(elements)
    for size in range(len(labels) + 1):
        for chosen in combinations(labels, size):
            yield frozenset(chosen)


def immutable(tree):
    if isinstance(tree, str):
        return tree
    return tuple(map(immutable, tree))


@cache
def observed(tree):
    if isinstance(tree, str):
        return frozenset({tree})
    return observed(tree[0]) | observed(tree[1])


@cache
def star_cost(tree, available):
    wanted = observed(tree)
    assert wanted <= available
    if len(wanted) == 1:
        return int(wanted != available)
    left, right = tree
    need_left, need_right = observed(left), observed(right)
    best = None
    for extras in subsets(available - wanted):
        retained = wanted | extras
        immediate = int(retained != available)
        if need_left & need_right:
            value = immediate + star_cost(left, retained) + star_cost(right, retained)
            best = value if best is None else min(best, value)
        else:
            for extra_left in subsets(extras):
                to_left = need_left | extra_left
                value = immediate + star_cost(left, to_left) + star_cost(right, retained - to_left)
                best = value if best is None else min(best, value)
    return best


def check_figure_seven():
    taxa = tuple('ABCDEF')
    species = ['A', ['B', 'C', 'D', ['E', 'F']]]
    gene = ['A', [['C', 'E'], ['D', ['E', 'F']]]]
    names = {name: 1 << i for i, name in enumerate(taxa)}
    compiled = compile_gene(gene, names)
    # Fig. 7d has a skipped F group and combined groups {D,B} and {C,B}.
    assert source_score(species, taxa, compiled) == (1, 2)
    assert decomposed_score(species, names, compiled) == 3


def check_star():
    rng = Random(60293)
    taxa = tuple('abcde')
    names = {name: 1 << i for i, name in enumerate(taxa)}
    full = sum(names.values())
    for _ in range(120):
        allowed_labels = rng.sample(taxa, rng.randint(1, len(taxa)))
        pool = [rng.choice(allowed_labels) for _ in range(rng.randint(1, 9))]
        while len(pool) > 1:
            left = pool.pop(rng.randrange(len(pool)))
            right = pool.pop(rng.randrange(len(pool)))
            pool.append([left, right])
        tree = pool[0]
        binary = immutable(tree)
        wanted = observed(binary)
        root_capacity = wanted if len(wanted) == 1 else frozenset(taxa)
        compiled = compile_gene(tree, names)
        assert local_loss(compiled, full, tuple(names.values())) == star_cost(binary, root_capacity)
    assert infer(list('abcd'), [['a', 'b'], ['c', 'd']])['minimum_losses'] == 0
    assert sum(local_loss(compile_gene(tree, names), 15, (1, 2, 4, 8))
               for tree in (['a', 'b'], ['c', 'd'])) == 2


if __name__ == '__main__':
    check_figure_seven()
    check_star()
    print('Published Fig. 7 and the independent retained-capacity oracle agree with the scorer.')
