"""Exact checks using literal path enumeration and exhaustive anchor chains."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from corridor import (PairHMM, Transition, band, certified_viterbi, chain_anchors,
                      extra_gap_bound, mandatory_match, maximal_seed_anchors,
                      path_rows, run, suffix_bound)


def model(symmetric=True):
    def e(target, move, n, d):
        return Transition(target, move, Q(n, d))

    end = {"S": 0, "M": Q(1, 32), "X1": Q(1, 8), "X2": Q(1, 4),
           "Y1": Q(1, 8), "Y2": Q(1, 4)}
    outgoing = {
        "S": (e("M", "M", 15, 16), e("X1", "X", 1, 32), e("Y1", "Y", 1, 32)),
        "M": (e("M", "M", 15, 16), e("X1", "X", 1, 64), e("Y1", "Y", 1, 64)),
        "X1": (e("M", "M", 5, 8), e("X2", "X", 1, 4)),
        "X2": (e("M", "M", 1, 4), e("X2", "X", 1, 2)),
        "Y1": (e("M", "M", 5, 8), e("Y2", "Y", 1, 4)),
        "Y2": (e("M", "M", 1, 4), e("Y2", "Y", 1, 2)),
    }
    if not symmetric:
        outgoing["X2"] = (e("M", "M", 1, 4), e("X2", "X", 3, 4))
        end["X2"] = 0
    alphabet = "ACGT"
    diagonal = {(a, b): Q(15, 64) if a == b else Q(1, 192)
                for a, b in product(alphabet, repeat=2)}
    emissions = {a: Q(1, 4) for a in alphabet}
    assert all(sum(t.probability for t in edges) + end[state] == 1
               for state, edges in outgoing.items())
    assert sum(diagonal.values()) == sum(emissions.values()) == 1
    return PairHMM(outgoing, end, diagonal, emissions, emissions)



def original_graph():
    """Figure 1 with a rational JC point, one head state and a geometric tail."""
    opening, e = Q(1, 16), Q(1, 32)
    stay = 1 - e
    from_match = (Transition("M", "M", stay * (1 - opening)),
                  Transition("X1", "X", stay * opening / 2),
                  Transition("Y1", "Y", stay * opening / 2))
    outgoing = {"S": from_match, "M": from_match}
    for letter in "XY":
        for age, to_match in ((1, Q(5, 8)), (2, Q(1, 3))):
            outgoing[letter + str(age)] = (Transition("M", "M", stay * to_match),
                                           Transition(letter + "2", letter, stay * (1 - to_match)))
    end = dict.fromkeys(outgoing, e)
    diagonal = {(a, b): Q(61 if a == b else 1, 256) for a, b in product("ACGT", repeat=2)}
    single = dict.fromkeys("ACGT", Q(1, 4))
    assert all(sum(transition.probability for transition in row) + e == 1
               for row in outgoing.values())
    assert sum(diagonal.values()) == 1
    return PairHMM(outgoing, end, diagonal, single, single)

def literal(hmm, x, y, i, j, s, trace=()):
    trace = (*trace, (i, j, s))
    if i == len(x) and j == len(y):
        yield hmm.end.get(s, 0), trace
        return
    for edge in hmm.outgoing[s]:
        dx, dy = {"M": (1, 1), "X": (1, 0), "Y": (0, 1)}[edge.move]
        if i + dx > len(x) or j + dy > len(y):
            continue
        emission = (hmm.diagonal[x[i], y[j]] if dx and dy
                    else hmm.single_x[x[i]] if dx else hmm.single_y[y[j]])
        for value, suffix in literal(hmm, x, y, i + dx, j + dy, edge.target, trace):
            yield value * emission * edge.probability, suffix


def is_in(trace, rows):
    return all(rows[i][0] <= j <= rows[i][1] for i, j, _ in trace)


def is_match(trace, i, j):
    return any((a, b, c, d) == (i, j, i + 1, j + 1)
               for (a, b, _), (c, d, _) in zip(trace, trace[1:]))


def verify(rng):
    totals = Counter()
    false_anchor = None
    for trial in range(200):
        hmm = model(symmetric=(trial % 2 == 0))
        n, m = rng.randrange(8), rng.randrange(8)
        x, y = (''.join(rng.choices("ACGT", k=k)) for k in (n, m))
        all_paths = list(literal(hmm, x, y, 0, 0, "S"))
        best = max((v for v, _ in all_paths), default=Q(0))
        optimum, rows, _ = certified_viterbi(hmm, x, y, k=2)
        assert best == optimum.score
        totals["literal path scores"] += len(all_paths)
        totals["exact optima"] += 1
        upper = suffix_bound(hmm, x, y)
        anchors = maximal_seed_anchors(x, y, 2)
        chain = chain_anchors(anchors)
        base = path_rows(n, m, chain)
        for radius in (0, 1, 2):
            rows = band(base, m, radius)
            r = run(hmm, x, y, rows, upper)
            exact_inside = max((v for v, path in all_paths if is_in(path, rows)), default=0)
            exact_outside = max((v for v, path in all_paths if not is_in(path, rows)), default=0)
            assert r.score == exact_inside and r.escape >= exact_outside
            totals["first-exit comparisons"] += 1
            for i, j, ei, _ in chain:
                for k in range(ei - i):
                    if mandatory_match(hmm, x, y, rows, r, i + k, j + k):
                        assert all(is_match(p, i + k, j + k) for v, p in all_paths if v == best)
                        totals["mandatory matches"] += 1
            if radius == 0 and best > r.score and chain and false_anchor is None:
                for i, j, c, _ in chain:
                    if any(not is_match(p, i + k, j + k)
                           for v, p in all_paths if v == best for k in range(c - i)):
                        false_anchor = (x, y, chain, r.score, best)
                        break
        for i, j in product(range(n + 1), range(m + 1)):
            for state in ("M", "X1", "Y2"):
                exact = max((v for v, _ in literal(hmm, x, y, i, j, state)), default=0)
                assert exact <= upper(i, j, state)
                totals["suffix bound comparisons"] += 1
        if best:
            limit = extra_gap_bound(hmm, n, m, best)
            for score, trace in all_paths:
                if score == best:
                    diag = sum(c - a == d - b == 1
                               for (a, b, _), (c, d, _) in zip(trace, trace[1:]))
                    assert min(n, m) - diag <= limit
                    totals["gap budgets"] += 1

    for _ in range(100):
        choices = set()
        for _ in range(8):
            i, j = rng.randrange(8), rng.randrange(8)
            size = rng.randrange(1, 4)
            choices.add((i, j, i + size, j + size))
        choices = sorted(choices)
        best = 0
        for size in range(len(choices) + 1):
            for subset in combinations(choices, size):
                if all(a[2] <= b[0] and a[3] <= b[1] for a, b in zip(subset, subset[1:])):
                    best = max(best, sum(c - a for a, _, c, _ in subset))
        assert sum(c - a for a, _, c, _ in chain_anchors(choices)) == best
        totals["anchor chain comparisons"] += 1

    assert false_anchor is not None
    x, y, hmm = "CTGATGC", "AGTGCTC", model()
    anchors = chain_anchors(maximal_seed_anchors(x, y, 3))
    assert anchors == ((4, 2, 7, 5),)
    anchored = run(hmm, x, y, path_rows(7, 7, anchors), suffix_bound(hmm, x, y))
    exact, _, _ = certified_viterbi(hmm, x, y, k=3)
    assert 0 < anchored.score < exact.score <= anchored.escape
    assert not is_match(exact.history, 4, 2)
    print("Feasible incorrect hard anchor", x, y, anchored.score, exact.score)
    print("A misleading seed chain required expansion", false_anchor)
    print(dict(totals))

    hmm = model()
    x = ''.join(rng.choices("ACGT", k=200))
    examples = (("unchanged", x), ("one replacement", x[:70] + ("A" if x[70] != "A" else "C") + x[71:]),
                ("seven-character insertion", x[:85] + "GTCAAGT" + x[85:]))
    for label, y in examples:
        result, _, visited = certified_viterbi(hmm, x, y, k=8)
        total_free = (len(x) + 1) * (len(y) + 1)
        dense = run(hmm, x, y, [(0, len(y))] * (len(x) + 1))
        assert result.score == dense.score
        print(label, visited, total_free)


    hmm = original_graph()
    x = ''.join(rng.choices("ACGT", k=100))
    for y in (x, x[:30] + "CAT" + x[30:], x[:70] + ("A" if x[70] != "A" else "C") + x[71:]):
        exact, _, visited = certified_viterbi(hmm, x, y, k=7)
        dense = run(hmm, x, y, [(0, len(y))] * (len(x) + 1))
        assert exact.score == dense.score
        print("Figure 1 model", visited, (len(x) + 1) * (len(y) + 1))


if __name__ == "__main__":
    verify(Random(94172))
