"""Exact checks with rational Markov matrices and exhaustive small profiles."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import json

from pooled import PAIRINGS, Unresolved, compact_counts, compact_features, numerical_rank, resolve_pools


def multiply(left, right):
    return [[sum(x * y for x, y in zip(row, column, strict=True))
             for column in zip(*right, strict=True)] for row in left]


def identity(size):
    return [[Q(i == j) for j in range(size)] for i in range(size)]


def matrix_rank(matrix):
    work = [list(map(Q, row)) for row in matrix]
    rank = 0
    for col in range(len(work[0])):
        chosen = next((i for i in range(rank, len(work)) if work[i][col]), None)
        if chosen is None:
            continue
        work[rank], work[chosen] = work[chosen], work[rank]
        for i in range(rank + 1, len(work)):
            if not work[i][col]:
                continue
            ratio = work[i][col] / work[rank][col]
            work[i] = [first - ratio * second
                       for first, second in zip(work[i], work[rank], strict=True)]
        rank += 1
        if rank == len(work):
            break
    return rank


class RationalTree:
    def __init__(self, profile, states):
        self.states = states
        self.prior = [Q(2 * (i + 1), states * (states + 1)) for i in range(states)]
        self.parent = {}
        self.children = [[] for _ in range(4 * len(profile))]
        self.edges = {}
        self.profile = profile
        self.root = self.scaffold(tuple(range(len(profile))))

    def vertex(self, children):
        parent = len(self.children)
        self.children.append(list(children))
        for child in children:
            self.parent[child] = parent
            weights = [1 + (i + child) % self.states for i in range(self.states)]
            retain = Q(2 + child % 3, 7)
            self.edges[child] = [[retain * (i == j) + (1 - retain) * Q(weights[j], sum(weights))
                                  for j in range(self.states)] for i in range(self.states)]
        return parent

    def scaffold(self, blocks):
        if len(blocks) == 1:
            block = blocks[0]
            pairs = [self.vertex([4 * block + leaf for leaf in pair])
                     for pair in PAIRINGS[self.profile[block]]]
            return self.vertex(pairs)
        return self.vertex((self.scaffold(blocks[:1]), self.scaffold(blocks[1:])))

    @lru_cache(maxsize=None)
    def ancestors(self, vertex):
        if vertex == self.root:
            return (vertex,)
        return (vertex, *self.ancestors(self.parent[vertex]))

    @lru_cache(maxsize=None)
    def transition(self, ancestor, descendant):
        if ancestor == descendant:
            return identity(self.states)
        return multiply(self.transition(ancestor, self.parent[descendant]),
                        self.edges[descendant])

    @lru_cache(maxsize=None)
    def marginal(self, vertex):
        return multiply([self.prior], self.transition(self.root, vertex))[0]

    @lru_cache(maxsize=None)
    def pair_mass(self, left, right):
        right_ancestors = set(self.ancestors(right))
        lca = next(v for v in self.ancestors(left) if v in right_ancestors)
        p = self.transition(lca, left)
        q = self.transition(lca, right)
        shared = self.marginal(lca)
        return [[sum(shared[h] * p[h][i] * q[h][j] for h in range(self.states))
                 for j in range(self.states)] for i in range(self.states)]

    def subflattening(self, pool, trial):
        left, right = compact_features(pool, trial, self.states)
        matrix = [[Q(1)] + [self.marginal(v)[i] for v, i in right]]
        for v, i in left:
            matrix.append([self.marginal(v)[i]]
                          + [self.pair_mass(v, w)[i][j] for w, j in right])
        return matrix

    def probability(self, observed):
        def likelihood(vertex):
            if not self.children[vertex]:
                return [int(observed.get(vertex, i) == i) for i in range(self.states)]
            result = [Q(1)] * self.states
            for child in self.children[vertex]:
                branch = likelihood(child)
                for i, row in enumerate(self.edges[child]):
                    result[i] *= sum(p * value for p, value in zip(row, branch, strict=True))
            return result
        return sum(p * value for p, value in zip(self.prior, likelihood(self.root), strict=True))

    def flattening(self, pool, trial):
        sides = [[], []]
        for block, pairing in zip(pool, trial, strict=True):
            for side, leaves in enumerate(PAIRINGS[pairing]):
                sides[side].extend(4 * block + leaf for leaf in leaves)
        patterns = list(product(range(self.states), repeat=len(sides[0])))
        return [[self.probability(dict(zip(sides[0] + sides[1], row + col, strict=True)))
                 for col in patterns] for row in patterns]

    def parsimony(self, assignment):
        costs = []
        for vertex, children in enumerate(self.children):
            if children:
                costs.append(tuple(sum(min(costs[c][i], 1 + costs[c][1 - i])
                                       for c in children) for i in range(2)))
            else:
                costs.append(tuple(int(assignment[vertex] not in (-1, i)) * 100
                                   for i in range(2)))
        return min(costs[self.root])


def verify():
    cases = Counter()
    for states in [2, 3, 4]:
        for truth in [(0, 0), (0, 1), (1, 2)]:
            model = RationalTree(truth, states)
            for trial in product(range(3), repeat=2):
                pool = (0, 1)
                wrong = sum(p != t for p, t in zip(truth, trial, strict=True))
                assert matrix_rank(model.subflattening(pool, trial)) == 1 + (states - 1) * (2 + wrong)
                cases["exact_compact_markov_ranks"] += 1
                if states == 2 and truth == (1, 2):
                    assert matrix_rank(model.flattening(pool, trial)) == 2 ** (2 + wrong)
                    cases["exact_full_markov_ranks"] += 1

    profiles = list(product(range(3), repeat=2))
    models = [RationalTree(truth, 2) for truth in profiles]
    for assignment in product((-1, 0, 1), repeat=8):
        if 0 not in assignment or 1 not in assignment:
            continue
        mixed = [i for i in range(2) if {0, 1} <= set(assignment[4*i:4*i+4])]
        bits = [model.parsimony(assignment) == 1 for model in models]
        if len(mixed) == 2:
            assert not any(bits)
        elif not mixed:
            assert len(set(bits)) == 1
        else:
            for resolution in range(3):
                assert len({bit for bit, profile in zip(bits, profiles, strict=True)
                            if profile[mixed[0]] == resolution}) == 1
        cases["arbitrary_boolean_marginals"] += 1

    for size in range(1, 8):
        pilot = tuple(i % 3 for i in range(size))
        for truth in product(range(3), repeat=size):
            wrong = sum(p != t for p, t in zip(pilot, truth, strict=True))
            for cap in range(1, size + 1):
                def oracle(pool, proposals):
                    score = len(pool) + sum(truth[i] != pairing
                                            for i, pairing in zip(pool, proposals, strict=True))
                    return 1 + 3 * score
                estimate, calls = resolve_pools(pilot, 4, oracle, cap)
                assert estimate == truth
                assert calls <= (size + cap - 1) // cap + wrong * ((cap - 1).bit_length() + 1)
                cases["adaptive_resolutions"] += 1

    site_vectors = [(0, 1, 0, 1, 0, 0, 1, 1), (1, 0, 1, 0, 1, 1, 0, 0)]
    assert compact_counts(site_vectors, (0, 1), (0, 0), 2)[0][0] == 2
    assert numerical_rank([3.0, 3.0, 1.0, 0.0], 2.0) == 2

    def check_unresolved(callback):
        try:
            callback()
        except Unresolved:
            cases["detected_invalid_or_tied_inputs"] += 1
        else:
            raise AssertionError("invalid query should be unresolved")

    check_unresolved(lambda: numerical_rank([2.0, 1.0], 2.0))
    check_unresolved(lambda: resolve_pools((0, 0), 4, lambda pool, proposals: 1))
    # A four-block pool claims one error. The measured two-block half claims two.
    check_unresolved(lambda: resolve_pools((0, 0, 0, 0), 4,
                                            lambda pool, proposals: 1 + 3 * (len(pool) + 1 + (len(pool) == 2))))
    return dict(cases)


if __name__ == "__main__":
    data = json.dumps(verify(), indent=2) + "\n"
    result = Path(__file__).with_name("results.json")
    if result.exists():
        assert data == result.read_text()
    else:
        result.write_text(data)
    print(data, end="")
