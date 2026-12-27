"""Adversarial schedules and an independent finite minimax recursion for cherry probes."""
from functools import cache
from itertools import combinations, product

from solver import enumerate_trees, resilient, substitutes
from verify import displayed, spine, trees


def minimax(k, e, z):
    """Query a bit. A substitution uses one error and a blank uses one erasure."""
    @cache
    def solve(states, erased):
        if len(states) == 1:
            return 0
        costs = []
        for i in range(k):
            if len({bits[i] for bits, _ in states}) == 1:
                continue
            children = []
            for bit in (0, 1):
                child = tuple((bits, left-(bits[i] != bit)) for bits, left in states
                              if bits[i] == bit or left)
                children.append(solve(child, erased))
            if erased:
                children.append(solve(states, erased-1))
            costs.append(1+max(children))
        return min(costs)

    return solve(tuple((bits, e) for bits in product((0, 1), repeat=k)), z)


def fixed_cost(k, e, z):
    """Enumerate multiplicities and test all distances between codewords."""
    d = 2*e+z+1
    choices = tuple(product((0, 1), repeat=k))
    return min(sum(counts) for counts in product(range(d+1), repeat=k)
               if all(sum(counts[i] for i in range(k) if x[i] != y[i]) >= d
                      for x, y in combinations(choices, 2)))


def check_schedule(n, pool, feasible, truth, e, z):
    class Branch(Exception):
        pass

    def explore(history, left, blanks):
        def query(q):
            if q not in history:
                raise Branch(q)
            return history[q]

        try:
            out, replies = resilient(n, pool, query, e, z)
        except Branch as request:
            q, = request.args
            answer = displayed(truth, q)
            choices = [explore({**history, q: answer}, left, blanks)]
            if left:
                a, b, c, d = sorted(q)
                for x in (b, c, d):
                    side = frozenset((a, x))
                    other = frozenset((side, q-side))
                    if other != answer:
                        choices.append(explore({**history, q: other}, left-1, blanks))
            if blanks:
                choices.append(explore({**history, q: None}, left, blanks-1))
            return max(choices)
        assert out == truth and replies == history
        score = lambda tree: sum(displayed(tree, q) == reply for q, reply in replies.items())
        assert all(score(t) < score(truth) for t in feasible if t != truth)
        assert len(replies) <= (len(pool)-n+3)*(e+1)+e+z
        return len(replies)

    return explore({}, e, z)


def check_threshold(k):
    """Every available distinct probe can receive the same answer under two targets."""
    n = 3*k+3
    fixed, options = spine(k)
    base = fixed | {a for a, _ in options}
    a, b = options[0]
    alt = base - {a} | {b}
    supports = [frozenset(q) for q in combinations(range(n), 4)]
    left = {q: displayed(base, q) for q in supports}
    right = {q: displayed(alt, q) for q in supports}
    disputes = [q for q in supports if left[q] != right[q]]
    assert set(disputes) == {q for q in supports if a | b <= q}
    assert len(disputes) == n-3
    for z in range(n-2):
        e = (len(disputes)-z+1)//2
        table = left.copy()
        for q in disputes[:z]:
            table[q] = None
        for q in disputes[z:z+e]:
            table[q] = right[q]
        for target in (left, right):
            assert sum(u is None for u in table.values()) <= z
            assert sum(u != target[q] for q, u in table.items() if u is not None) <= e


def verify():
    for k in (1, 2, 3):
        check_threshold(k)
    for k, e, z in ((1, 1, 0), (1, 0, 2), (2, 1, 1), (2, 2, 0), (3, 1, 1)):
        n = 3*k+3
        backbone, options = spine(k)
        pool = backbone | {s for pair in options for s in pair}
        feasible = enumerate_trees(n, pool)
        for a, b in options:
            witnesses = list(substitutes(n, a, b))
            assert len(witnesses) == len(set(witnesses)) == n-3
            assert all(len(q) == 4 and len({displayed(t, q) for t in feasible}) == 2
                       for q in witnesses)
        worst = max(check_schedule(n, pool, feasible, t, e, z) for t in feasible)
        assert worst == minimax(k, e, z) == k*(e+1)+e+z
        assert fixed_cost(k, e, z) == k*(2*e+z+1)
    sample = trees(6)
    for guides in ((sample[1], sample[53]), (sample[11], sample[65], sample[30])):
        pool = frozenset.union(*guides)
        feasible = frozenset(t for t in sample if t <= pool)
        for truth in feasible:
            check_schedule(6, pool, feasible, truth, 1, 0)
    print("Adversarial recovery, score uniqueness and minimax checks passed.")


if __name__ == '__main__':
    verify()
