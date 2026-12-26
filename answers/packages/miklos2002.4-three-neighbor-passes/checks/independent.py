"""Check synthetic scores using independent newborn-queue probabilities."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from verify import Branch, joint_pair, optimal_star, pair_traces, reorient


def family_score(parent, child, path, branch):
    queue = []
    survived = [True]
    queue.append([])
    link, next_child = -1, 0
    survival = Q(1)
    for step in path:
        if step != 'I':
            link += 1
            queue.append([])
            survived.append(step == 'M')
            if step == 'M':
                survival *= branch.survival * branch.letter(parent[link], child[next_child])
                next_child += 1
            else:
                survival *= 1 - branch.survival
        else:
            queue[-1].append(child[next_child])
            next_child += 1
    assert link + 1 == len(parent) and next_child == len(child)

    def queue_weight(letters, alive):
        first = branch.birth if alive else branch.birth_after_death
        if not letters:
            return 1 - first
        return first * branch.birth ** (len(letters) - 1) * (1 - branch.birth) * prod(
            branch.pi[x] for x in letters
        )

    return survival * prod(queue_weight(q, live) for q, live in zip(queue, survived))


def prior(word, pi):
    return (1 - Branch.rho) * Branch.rho ** len(word) * prod(pi[a] for a in word)


def joint_star(center, neighbors, traces, branches):
    return prior(center, branches[0].pi) * prod(
        family_score(center, neighbor, path, branch)
        for neighbor, path, branch in zip(neighbors, traces, branches)
    )


def verify_independently():
    pi = (Q(1, 3), Q(2, 3))
    branches = tuple(Branch(x, pi) for x in (Q(2, 5), Q(3, 7), Q(7, 9)))
    words = [word for length in range(3) for word in product(range(2), repeat=length)]
    for parent, child, branch in product(words, words, branches):
        for path in pair_traces(len(parent), len(child)):
            exact = prior(parent, pi) * family_score(parent, child, path, branch)
            assert joint_pair(parent, child, path, branch) == exact
            assert prior(child, pi) * family_score(child, parent, reorient(path), branch) == exact
    fixtures = (((), (), ()), ((0,), (), (1,)), ((0,), (1,), (0,)), ((1, 0), (0,), ()))
    for neighbors in fixtures:
        expected = Q(0)
        for length in range(2 * sum(map(len, neighbors)) + 2):
            for center in product(range(2), repeat=length):
                weight = prior(center, pi) * prod(
                    max(family_score(center, neighbor, path, branch)
                        for path in pair_traces(length, len(neighbor)))
                    for neighbor, branch in zip(neighbors, branches)
                )
                expected = max(expected, weight)
        optimum, center, paths = optimal_star(neighbors, branches)
        assert optimum == expected == joint_star(center, neighbors, paths, branches)


if __name__ == '__main__':
    verify_independently()
    print('Independent newborn queues agree with ordered trace inversion and full-star maxima')
