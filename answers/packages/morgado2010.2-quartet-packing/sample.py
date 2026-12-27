"""Generate and independently score trees represented by nested pairs."""
from itertools import combinations
import random


def hierarchy(t):
    if isinstance(t, int):
        return {frozenset([t])}
    sides = hierarchy(t[0]) | hierarchy(t[1])
    return sides | {frozenset.union(*sides)}


def table(n, sides):
    def entry(a, b, c, d):
        for s in sides:
            if (a in s) + (b in s) + (c in s) + (d in s) == 2:
                return str(next(i for i, x in enumerate((b, c, d))
                                if (x in s) == (a in s)))
        raise ValueError("Unresolved quartet")
    return "".join(entry(*q) for q in combinations(range(n), 4))


def sample(n, percent, seed):
    rng = random.Random(seed)
    parts = list(range(n))
    while len(parts) > 1:
        parts.append((parts.pop(rng.randrange(len(parts))),
                      parts.pop(rng.randrange(len(parts)))))
    digits = list(table(n, hierarchy(parts[0])))
    order = list(range(len(digits)))
    rng.shuffle(order)
    for i in order[:(len(order) * percent + 50) // 100]:
        digits[i] = str((int(digits[i]) + rng.choice([1, 2])) % 3)
    return "".join(digits)
