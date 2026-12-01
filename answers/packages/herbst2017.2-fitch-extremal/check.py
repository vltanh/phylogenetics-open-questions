"""Independent finite checks. Run with python check.py."""
from itertools import product
from fractions import Fraction
from fitch import audit, even_initial, odd_support, fit


def merge(left, right):
    return (left & right) or (left | right)


def check_profiles():
    # Explicit subsets. The only symmetry exploited is fixing the target letter.
    rows = 0
    for r in range(2, 10):
        costs = {1 << i: int(i == 0) for i in range(r)}
        for h in range(15):
            for s, c in costs.items():
                if r % 2 and s & 1:
                    assert odd_support(r, h, s.bit_count()) == c
                    rows += 1
                elif r % 2 == 0 and s == 1 and h <= r:
                    assert even_initial(r, h) == c
                    rows += 1
            if h == 14:
                break
            updated = {}
            for s, x in costs.items():
                for t, y in costs.items():
                    key = merge(s, t)
                    cost = x + y
                    if key not in updated or cost < updated[key]:
                        updated[key] = cost
            costs = updated
    return rows


def check_fit():
    """Directly color every leaf, retaining all identities and exact costs."""
    from math import inf

    cases = 0
    shapes = [{}, {0: (1, 2)}, {0: (1, 2), 2: (3, 4)},
              {0: (1, 2), 1: (3, 4), 2: (5, 6)},
              {0: (1, 2), 2: (3, 4), 4: (5, 6), 6: (7, 8)}]
    for children in shapes:
        vertices = {0} | {x for pair in children.values() for x in pair}
        leaves = sorted(vertices - children.keys())
        def fold(labels):
            msg = {t: 1 << c for t, c in labels.items()}
            for v in reversed(sorted(children)):
                x,y = children[v]
                msg[v] = merge(msg[x], msg[y])
            return msg[0]
        for r in range(2, 6):
            for trial in range(4):
                tips = {x: (Fraction((x+trial) % 3-1, 2), Fraction((2*x+trial) % 5-1, 3))
                        for x in leaves}
                if trial == 2:
                    tips[leaves[0]] = (None, 0)
                if trial == 3:
                    tips[leaves[-1]] = (0, None)
                minima = {}
                for assignment in product(range(r), repeat=len(leaves)):
                    labels = dict(zip(leaves,assignment))
                    values = [tips[t][int(c == 0)] for t,c in labels.items()]
                    if None not in values:
                        s = fold(labels)
                        minima[s] = min(minima.get(s, inf), sum(values))
                for s in range(1, 1 << r):
                    target = [c for c in range(r) if s >> c & 1]
                    cost, labels = fit(r, children, tips, target)
                    assert cost == minima.get(s,inf)
                    if labels is not None:
                        assert set(labels) == set(leaves) and fold(labels) == s
                        assert sum(tips[t][int(c == 0)] for t,c in labels.items()) == cost
                    cases += 1
    return cases


def check_audit():
    """Brute-force observed-tip edits, including ambiguous and forbidden goals."""
    from math import inf

    children = {0: (1, 2), 2: (3, 4)}
    tips = (1, 3, 4)
    def root_set(values):
        left, mid, right = (1 << state for state in values)
        return merge(left, merge(mid, right))
    cases = 0
    for size in (2, 3, 4):
        alphabet = tuple(range(size))
        characters = list(product(alphabet, repeat=3))
        for original in characters:
            for forbidden in (False, True):
                weights = (None if forbidden else 0, Fraction(3,2), 1)
                prices = dict(zip(tips, weights))
                labels = dict(zip(tips, original))
                result = audit(alphabet, children, labels, 0, prices)
                assert sum(1 << b for b in result["original_root_set"]) == root_set(original)
                opt = [inf,inf]
                for alt in characters:
                    changes = [w for w, old, new in zip(weights, original, alt) if old != new]
                    if None in changes:
                        continue
                    mask = root_set(alt)
                    if mask != 1:
                        opt[0] = min(opt[0],sum(changes))
                    if not mask & 1:
                        opt[1] = min(opt[1],sum(changes))
                for k,key in enumerate(("lose_unique","exclude")):
                    witness = result[key]
                    if opt[k] == inf:
                        assert witness is None
                    else:
                        assert Fraction(witness["cost"]) == opt[k]
                        edits = witness["edits"]
                        new = [edits.get(t, labels[t]) for t in tips]
                        mask = root_set(new)
                        assert mask == sum(1 << b for b in witness["root_set"])
                        assert mask != 1 and (k == 0 or not mask & 1)
                        assert sum(prices[t] for t in edits) == opt[k]
                    cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_profiles()} exact set minima; {check_fit()} inverse-fit comparisons; "
          f"{check_audit()} site-edit comparisons")
