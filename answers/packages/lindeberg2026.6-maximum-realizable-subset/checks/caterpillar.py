"""One-third approximation for weighted LCA comparisons on an unrestricted DAG."""
from collections import defaultdict
import argparse
import json


def normalize(n, rows):
    if type(n) is not int or n < 1:
        raise ValueError("the taxon count must be a positive integer")
    items = defaultdict(int)
    for row in rows:
        if len(row) not in (4, 5):
            raise ValueError("rows contain four labels and an optional integer weight")
        a, b, c, d = row[:4]
        weight = row[4] if len(row) == 5 else 1
        if any(type(i) is not int or not 0 <= i < n for i in (a,b,c,d)):
            raise ValueError("label outside the taxon set")
        if type(weight) is not int or weight < 0:
            raise ValueError("weights must be nonnegative integers")
        items[tuple(sorted((a,b))),tuple(sorted((c,d)))] += weight
    return items


def event(left, right):
    """Constant predicate, or first label among U belongs to good."""
    if left == right:
        return True
    if right[0] == right[1]:
        return False
    if left[0] == left[1] and left[0] in right:
        return True
    return frozenset(left + right), frozenset(right) - frozenset(left)


def fits(left, right, ranks):
    if left == right:
        return True
    if right[0] == right[1]:
        return False
    right_depth = min(ranks[x] for x in right)
    if left[0] == left[1]:
        return ranks[left[0]] >= right_depth
    return min(ranks[x] for x in left) > right_depth


def approximate(n, rows):
    items = normalize(n, rows)
    remaining = set(range(n))
    pending = []
    for (left,right), weight in items.items():
        test = event(left, right)
        if isinstance(test,tuple):
            pending.append((*test,weight))
    order = []
    while remaining:
        gain = {x: 0 for x in remaining}
        for support, good, weight in pending:
            # All event denominators divide twelve.
            old = 12 * len(good) // len(support)
            for x in support:
                gain[x] += weight * (12 * int(x in good) - old)
        chosen = max(remaining, key=lambda x:(gain[x],-x))
        order.append(chosen)
        remaining.remove(chosen)
        pending = [t for t in pending if chosen not in t[0]]
    ranks = {x:i for i,x in enumerate(order)}
    kept = [(l,r,w) for (l,r),w in items.items() if fits(l,r,ranks)]
    return order, kept


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON with n and rows (a,b,c,d[,weight])')
    args = parser.parse_args()
    with open(args.input) as f:
        inp = json.load(f)
    order, retained = approximate(inp['n'], inp['rows'])
    print(json.dumps(dict(shallow_to_deep=order, retained=retained,
                          weight=sum(w for _,_,w in retained))))
