"""Compare the banded fixed-length tree alignment with a direct label-space optimizer."""

from functools import cache
from itertools import product
from math import inf


def edit(x, y):
    distance = list(range(len(y) + 1))
    for i, a in enumerate(x, 1):
        row = [i]
        for j, b in enumerate(y, 1):
            row.append(min(distance[j] + 1, row[-1] + 1, distance[j - 1] + (a != b)))
        distance = row
    return distance[-1]


def hamming(x, y):
    return sum(a != b for a, b in zip(x, y, strict=True))


def reduced(words):
    return tuple(word for i, word in enumerate(words) if i == 0 or word != words[i - 1])


@cache
def structures(lo, hi):
    if lo + 1 == hi:
        return (lo,)
    return tuple((l, r) for k in range(lo + 1, hi)
                 for l in structures(lo, k) for r in structures(k, hi))


def flatten(shape):
    # Leaves carry an input index. Each pair contains indices of its children.
    nodes = []

    def visit(node):
        if isinstance(node, int):
            nodes.append(node)
        else:
            left = visit(node[0])
            right = visit(node[1])
            nodes.append((left, right))
        return len(nodes) - 1

    visit(shape)
    return nodes


def optimal_column(nodes, allowed):
    costs = []
    for index, choices in enumerate(allowed):
        children = nodes[index]
        if isinstance(children, int):
            costs.append({entry: 0 for entry in choices})
            continue
        left, right = children
        costs.append({
            label: sum(min(subcost + (label != b) for b, subcost in costs[child].items())
                       for child in (left, right))
            for label in choices
        })
    return min(costs[-1].values())


def banded_shape(shape, words, alphabet, budget):
    nodes = flatten(shape)
    width = len(words[0])
    cap = budget + 1
    finish = (width,) * len(nodes)
    costs = {(0,) * len(nodes): 0}
    for reference in range(width + 1):
        band = range(max(0, reference - budget), min(width, reference + budget) + 1)
        for trailing in product(band, repeat=len(nodes) - 1):
            state = (reference, *trailing)
            if state == finish or state not in costs:
                continue
            old_cost = costs[state]
            for mask in range(1, 1 << len(nodes)):
                next_state = tuple(i + ((mask >> v) & 1) for v, i in enumerate(state))
                if any(i > width or abs(i - next_state[0]) > budget for i in next_state):
                    continue
                choices = []
                for index, node in enumerate(nodes):
                    if not (mask >> index) & 1:
                        choices.append((None,))
                    elif isinstance(node, int):
                        choices.append((words[node][state[index]],))
                    else:
                        choices.append(alphabet)
                score = old_cost + optimal_column(nodes, choices)
                if score < costs.get(next_state, cap):
                    costs[next_state] = score
    return costs.get(finish, cap)


def solves(words, alphabet, budget, metric):
    words = reduced(words)
    if len(words) > 2 * budget + 1:
        return False
    for shape in structures(0, len(words)):
        if metric is edit:
            cost = banded_shape(shape, words, alphabet, budget)
        else:
            nodes = flatten(shape)
            cost = sum(optimal_column(nodes, [(words[node][i],) if isinstance(node, int)
                       else alphabet for node in nodes]) for i in range(len(words[0])))
        if cost <= budget:
            return True
    return False


def independent_optimum(words, alphabet, metric):
    """Explicitly enumerate all possible allowed word labels in each interval."""
    candidates = tuple("".join(w) for w in product(alphabet, repeat=len(words[0])))

    @cache
    def best(lo, hi, parent):
        if lo + 1 == hi:
            return metric(parent, words[lo])
        return min(metric(parent, root) + best(lo, mid, root) + best(mid, hi, root)
                   for root in candidates for mid in range(lo + 1, hi))

    if len(words) == 1:
        return 0
    return min(best(0, mid, root) + best(mid, len(words), root)
               for root in candidates for mid in range(1, len(words)))


def verify():
    assert edit("010", "101") == 2 and hamming("010", "101") == 3
    alphabet = ("0", "1")
    cases = 0
    for width in range(3):
        labels = tuple("".join(w) for w in product(alphabet, repeat=width))
        for leaf_count in range(1, 4):
            for words in product(labels, repeat=leaf_count):
                for metric in (hamming, edit):
                    optimum = independent_optimum(words, alphabet, metric)
                    assert independent_optimum(reduced(words), alphabet, metric) == optimum
                    assert solves(words, alphabet, optimum, metric)
                    if optimum:
                        assert not solves(words, alphabet, optimum - 1, metric)
                    cases += 1
    for words in (("010", "101"), ("010", "101", "010"), ("0", "1", "0", "1"),
                  ("000", "001", "111", "111", "001"), ("01", "10", "00", "11")):
        for metric in (edit, hamming):
            optimum = independent_optimum(words, alphabet, metric)
            assert solves(words, alphabet, optimum, metric)
            assert not solves(words, alphabet, optimum - 1, metric)
            cases += 1
    print(f"{cases} independent label-space comparisons passed")


if __name__ == "__main__":
    verify()
