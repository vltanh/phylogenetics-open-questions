"""Exact search for a mixed NELP pair with one rational network fixed."""
import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def validate(g):
    seen, pending = set(), set()

    def visit(u):
        if u in pending:
            raise ValueError("cycle")
        if u in seen:
            return
        pending.add(u)
        if u != 'r' and len(g.get(u, {})) == 1:
            raise ValueError("funnel")
        for v, lengths in g.get(u, {}).items():
            if not lengths or min(lengths) <= 0:
                raise ValueError("invalid lengths")
            visit(v)
        pending.remove(u)
        seen.add(u)

    visit("r")
    if set(g)-seen or not g.get("r"):
        raise ValueError("unreachable vertex or empty root")
    if sum(not g.get(u) for u in seen) < 2:
        raise ValueError("expected at least two taxa")


def paths(g, u="r", p=()):
    if not g.get(u):
        yield p
        return
    for v, weights in g[u].items():
        for w in sorted(weights):
            yield from paths(g, v, p+(((p[-1][0] if p else 0)+w, v),))


def fork(a, b):
    common = 0
    while common < min(len(a), len(b)) and a[common] == b[common]:
        common += 1
    if {v for _, v in a[common:]} & {v for _, v in b[common:]}:
        return None
    return a[common-1][0] if common else F(0)


def display(ps):
    leaves = defaultdict(list)
    for p in ps:
        leaves[p[-1][1]].append(p)
    for choice in product(*(leaves[t] for t in sorted(leaves))):
        splits = tuple(fork(a, b) for a, b in combinations(choice, 2))
        if None not in splits:
            yield tuple(p[-1] for p in choice), splits


def nonempty(items):
    for k in range(1, len(items)+1):
        yield from combinations(items, k)


def options(p):
    depths = tuple(t for t, _ in p[:-1])
    possible = [()]+list(nonempty(depths))
    for group in nonempty(possible):
        if all(a != b[:len(a)] and b != a[:len(b)] for a, b in combinations(group, 2)):
            yield [(ds, p[-1]) for ds in group]


def partitions(n, prefix=(), used=0):
    if n == 0:
        yield prefix
        return
    for v in range(used+1):
        yield from partitions(n-1, prefix+(v,), max(used, v+1))


def realize(rows, partition):
    g = {}
    labels = iter(partition)
    for depths, end in rows:
        previous, last = "r", F(0)
        for t, v in [(d, next(labels)) for d in depths]+[end]:
            g.setdefault(previous, {}).setdefault(v, set()).add(t-last)
            previous, last = v, t
    return g


def least_size_example(target):
    """Resolve the attaining topology with a singleton stem and optional root leaves.

    Return whether the topology applies and the violating competitor, if any.
    """
    internal = {u for u in target if target[u]}
    if len(internal) != 5 or any(len(s) != 1 for out in target.values()
                                for s in out.values()):
        return False, None
    stems = internal.intersection(target["r"])
    if len(stems) != 1:
        return False, None
    o, = stems
    if len(target[o]) != 2 or not set(target[o]) <= internal:
        return False, None
    branch = [a for a in target[o] if internal.intersection(target[a])]
    if len(branch) != 1:
        return False, None
    v, = branch
    t, = set(target[o]) - {v}
    if len(target[v]) != 2 or t not in target[v] or not set(target[v]) <= internal:
        return False, None
    u, = set(target[v]) - {t}
    leaves = set(target[t])
    if (len(leaves) != 2 or leaves != set(target[u])
            or leaves.intersection(internal) or leaves.intersection(target["r"])):
        return False, None

    def length(i, j):
        return next(iter(target[i][j]))

    d, a = length(o, v), length(o, t)
    if length(v, u) != a or length(v, t) != d+a or target[t] != target[u]:
        return True, None
    g = {i: dict(target[i]) for i in ("r", o, t, u)}
    g["r"][o] = {length("r", o), length("r", o)+d}
    g[o] = {t: {a}, u: {d+a}}
    validate(g)
    result = list(paths(g))
    assert len({p[-1] for p in result}) < len(result)
    assert set(display(result)) == set(display(paths(target)))
    return True, g


def decide(target):
    validate(target)
    original = list(paths(target))
    if len({p[-1] for p in original}) != len(original):
        raise ValueError("target violates NELP")
    if sum(bool(adj) for adj in target.values()) < 5:
        return None
    matched, witness = least_size_example(target)
    if matched:
        return witness
    trees = set(display(original))
    # Product over the path keys. A collision needs a nonsingleton group.
    for groups in product(*(options(p) for p in original)):
        if all(len(group) == 1 for group in groups):
            continue
        rows = [r for group in groups for r in group]
        needed = set(rows)
        for partition in partitions(sum(len(ds) for ds, _ in rows)):
            g = realize(rows, partition)
            try:
                validate(g)
            except ValueError:
                continue
            observed = list(paths(g))
            if len(observed) != len(rows):
                continue
            if {(tuple(t for t, _ in p[:-1]), p[-1]) for p in observed} != needed:
                continue
            if set(display(observed)) == trees:
                return g
    return None


def profiles(g, u, singletons=True):
    ps = list(paths(g, u))
    table = defaultdict(set)
    if singletons:
        for p in ps:
            table[("single", p[-1][1])].add(p[-1][0])
    for p, q in combinations(ps, 2):
        if p[-1][1] == q[-1][1]:
            continue
        h = fork(p, q)
        if h is not None:
            arms = tuple(sorted((r[-1][1], r[-1][0]-h) for r in (p, q)))
            table[("fork", arms)].add(h)
    return list(table.values())


def adds(row, offsets):
    core = {x for x in row if all(x+d in row for d in offsets)}
    return {x+d for x in core for d in offsets} == row


def factors(table):
    candidates = set.intersection(*({x-min(r) for x in r} for r in table)) - {0}
    for subset in nonempty(sorted(candidates)):
        d = (F(0),)+subset
        if all(adds(row, d) for row in table):
            yield d


def screen(g):
    validate(g)
    ps = list(paths(g))
    if len({p[-1] for p in ps}) != len(ps):
        raise ValueError("target violates NELP")
    if sum(bool(adj) for adj in g.values()) < 5:
        return False
    return any(any(factors(profiles(g, u))) for u in g if u != "r" and g[u])


def encode(g):
    def label(u):
        return f"internal:{u}" if isinstance(u, int) else f"label:{u}"
    return [[label(u), label(v), list(map(str, sorted(w)))]
            for u, adj in g.items() for v, w in adj.items()]


if __name__ == "__main__":
    target = {u: {v: set(map(F, w)) for v, w in adj.items()}
              for u, adj in json.load(sys.stdin, parse_float=F).items()}
    if sys.argv[1:] == ["screen"]:
        print("unresolved" if screen(target) else "excluded")
    elif sys.argv[1:]:
        raise SystemExit("use screen or omit arguments for exhaustive search")
    else:
        witness = decide(target)
        print("excluded" if witness is None else json.dumps(encode(witness)))
