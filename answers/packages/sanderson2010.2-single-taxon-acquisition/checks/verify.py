"""Verify acquisition against literal unrooted binary tree restrictions, independently."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def loci(u, sets, chosen):
    """Taxa 0,1,2 denote a,b,c; ordinary taxon j is labelled 3+j."""
    taxa = set(range(u + 3))
    return [taxa - {0}, taxa - {1}, {0, 1, 2}] + [
        {1, 2} | {j + 3 for j in subset} | ({0} if i in chosen else set())
        for i, subset in enumerate(sets)
    ]


def weighted_greedy(u, sets, costs):
    """Return purchased locus indices on a coverable instance with nonnegative prices."""
    if len(costs) != len(sets) or any(c < 0 for c in costs):
        raise ValueError("Supply one nonnegative cost per set.")
    todo = set(range(u))
    chosen = []
    while todo:
        candidates = [(Fraction(c, len(todo & s)), i)
                      for i, (s, c) in enumerate(zip(sets, costs)) if todo & s]
        if not candidates:
            raise ValueError("The listed actions cannot cover every taxon.")
        _, i = min(candidates)
        chosen.append(i)
        todo -= sets[i]
    return chosen


def trees(n):
    """Leaf insertion at every edge generates each unrooted binary tree once."""
    result = [[(0, -1), (1, -1), (2, -1)]]
    for x in range(3, n):
        v = 1 - x
        result = [edges[:i] + edges[i + 1:] + [(a, v), (b, v), (x, v)]
                  for edges in result for i, (a, b) in enumerate(edges)]
    return result


@lru_cache(None)
def quartet_words(n):
    quartets = list(combinations(range(n), 4))
    words = []
    for edges in trees(n):
        neighbors = {}
        for v, w in edges:
            neighbors.setdefault(v, []).append(w)
            neighbors.setdefault(w, []).append(v)
        distances = []
        for start in range(n):
            d = {start: 0}
            queue = [start]
            for v in queue:
                for w in neighbors[v]:
                    if w not in d:
                        d[w] = d[v] + 1
                        queue.append(w)
            distances.append(d)
        word = []
        for a, b, c, d in quartets:
            sums = [distances[a][b] + distances[c][d], distances[a][c] + distances[b][d],
                    distances[a][d] + distances[b][c]]
            word.append(sums.index(min(sums)))
        words.append(word)
    return quartets, words


def tree_decisive(n, rows):
    quartets, words = quartet_words(n)
    columns = [i for i, q in enumerate(quartets) if any(set(q) <= r for r in rows)]
    restrictions = {tuple(word[i] for i in columns) for word in words}
    return len(restrictions) == len(words)


def verify():
    checks = signature_checks = 0
    for u in range(4):
        U = set(range(u))
        sets = [set(q) for k in range(u + 1) for q in combinations(range(u), k)]
        signatures = {}
        for states in product(range(3), repeat=len(sets)):
            # 0 omits a candidate; 1 offers it; 2 buys it.
            offered = [s for s, st in zip(sets, states) if st]
            chosen = {i for i, st in enumerate(st for st in states if st) if st == 2}
            rows = loci(u, offered, chosen)
            covered = set().union(*(offered[i] for i in chosen)) == U
            key = tuple(sorted({tuple(sorted(r)) for r in rows if 0 in r and 1 in r}))
            if key not in signatures:
                signatures[key] = tree_decisive(u + 3, rows)
                signature_checks += 1
            assert signatures[key] == covered
            checks += 1
    sets = [{0, 1}, {1, 2}, {0}, {2}]
    assert weighted_greedy(3, sets, [2, 3, 0, 1]) == [2, 3, 0]
    assert weighted_greedy(0, [], []) == []
    try:
        weighted_greedy(2, [{0}], [1])
    except ValueError:
        pass
    else:
        raise AssertionError("uncoverable instance accepted")
    print(f"{checks:,} acquisition plans, {signature_checks} distinct observed-row cases;"
          " literal trees through six taxa and greedy edge cases passed.")


if __name__ == "__main__":
    verify()
