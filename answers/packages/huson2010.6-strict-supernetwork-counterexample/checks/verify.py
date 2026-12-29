"""Independent exact checks from literal tree graphs and integer taxon masks."""

import json
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

import orders

SPECS = [("ad", "bc"), ("ac", "bd"), ("ab", "ce"), ("ab", "de")]
SCHEDULE = [
    (12, 6),
    (10, 7),
    (0, 6),
    (1, 6),
    (2, 7),
    (3, 7),
    (4, 6),
    (5, 6),
    (6, 8),
    (6, 11),
    (6, 13),
    (6, 15),
    (7, 9),
    (7, 14),
]


def mask(chars):
    return sum(1 << (ord(c) - ord("a")) for c in chars)


def canon(a, b):
    # Alphabetical-side order, matching the human witness table.
    key = lambda v: tuple(i for i in range(v.bit_length()) if v >> i & 1)
    return (a, b) if key(a) < key(b) else (b, a)


def name(p):
    return "|".join("".join(chr(97 + i) for i in range(5) if x >> i & 1) for x in p)


def compat(p, q):
    return any(not (a & b) for a in p for b in q)


def moves(p, q):
    for a, b in (p, p[::-1]):
        for c, d in (q, q[::-1]):
            if a & c and b & c and b & d and not a & d:
                r, s = canon(a, b | d), canon(a | c, d)
                if (r, s) != (p, q):
                    yield r, s


def graph_quartet(left, right, blocks):
    """Quartet graph, replacing each original leaf by a star on its block."""
    adj = {}
    labels = {}

    def edge(a, b):
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    edge("u", "v")
    for side, centre in [(left, "u"), (right, "v")]:
        for c in side:
            block = blocks[c]
            if len(block) == 1:
                z = ("leaf", block[0])
                edge(centre, z)
                labels[z] = block[0]
            else:
                z = ("star", c)
                edge(centre, z)
                for x in block:
                    leaf = ("leaf", x)
                    edge(z, leaf)
                    labels[leaf] = x
    # Check a literal connected acyclic graph with distinct leaf labels.
    seen = set()
    stack = ["u"]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        stack.extend(adj[v] - seen)
    assert len(seen) == len(adj)
    assert sum(map(len, adj.values())) // 2 == len(adj) - 1
    assert len(labels) == len(set(labels.values()))
    assert {v for v in adj if len(adj[v]) == 1} == set(labels)
    taxa = sum(1 << x for x in labels.values())
    splits = set()
    for a, children in adj.items():
        for b in children:
            side = set()
            stack = [a]
            while stack:
                x = stack.pop()
                if x in side:
                    continue
                side.add(x)
                stack.extend(y for y in adj[x] if not (x == a and y == b) and y not in side)
            A = sum(1 << labels[x] for x in side if x in labels)
            assert A and taxa ^ A
            splits.add(canon(A, taxa ^ A))
    assert all(compat(p, q) for p, q in combinations(splits, 2))
    return taxa, splits


def supported(p, T):
    U, splits = T
    a, b = p[0] & U, p[1] & U
    return not (a and b) or canon(a, b) in splits


@lru_cache(maxsize=16384)
def move(p, q):
    results = set(moves(p, q))
    assert len(results) <= 1
    if not results:
        return None
    r, s = next(iter(results))
    assert (p[0] | p[1]) & (r[0] | r[1]) == p[0] | p[1]
    assert (q[0] | q[1]) & (s[0] | s[1]) == q[0] | q[1]
    assert (r[0] | r[1]).bit_count() + (s[0] | s[1]).bit_count() > (p[0] | p[1]).bit_count() + (
        q[0] | q[1]
    ).bit_count()
    return r, s


def productive(state):
    for i, j in combinations(range(len(state)), 2):
        step = move(state[i], state[j])
        if step:
            after = list(state)
            after[i], after[j] = step
            yield tuple(after)


def every_order(trees, initial, targets):
    pending = [tuple(initial)]
    seen = set()
    answers = set()
    while pending:
        state = pending.pop()
        if state in seen:
            continue
        seen.add(state)
        children = list(productive(state))
        if children:
            pending.extend(children)
        else:
            strict = frozenset(
                (a, b)
                for a, b in state
                if a | b == 31
                and min(a.bit_count(), b.bit_count()) >= 2
                and all(supported((a, b), tree) for tree in trees)
            )
            answers.add(strict)
    assert answers == {frozenset(subset) for k in [1, 2] for subset in combinations(targets, k)}
    return answers


def check_explorer(trees, expected):
    data = json.loads(Path(__file__).with_name("profile.json").read_text())
    answer = orders.solve(data)
    start = [canon(mask(a), mask(b)) for a, b in answer["initial"]]
    seen = set()
    assert set(start) == set().union(*(edges for _, edges in trees))
    for row in answer["outcomes"]:
        state = start.copy()
        for i, j in row["moves"]:
            state[i], state[j] = move(state[i], state[j])
        assert next(productive(state), None) is None
        observed = {
            s for s in state if s[0] | s[1] == 31 and all(supported(s, tree) for tree in trees)
        }
        observed.update(canon(1 << x, 31 ^ (1 << x)) for x in range(5))
        assert observed == {canon(mask(a), mask(b)) for a, b in row["strict"]}
        bad = [(s, t) for s, t in combinations(observed, 2) if not compat(s, t)]
        assert len(bad) == len(row["crossings"])
        seen.add(frozenset((a, b) for a, b in observed if min(a.bit_count(), b.bit_count()) >= 2))
    assert seen == expected
    for malformed in [
        [],
        [{"taxa": ["x", "x"], "sides": []}],
        [{"taxa": list("abc"), "sides": [["d"]]}],
        [{"taxa": list("abcd"), "sides": [list("ab"), list("ac")]}],
    ]:
        try:
            orders.solve(malformed)
        except ValueError:
            pass
        else:
            raise AssertionError("Malformed profile accepted.")


def check_lift(initial, trees, blocks, n, bp, bq):
    def image(a):
        return sum(1 << x for i, c in enumerate("abcde") if a >> i & 1 for x in blocks[c])

    def lifted(pair):
        return canon(*map(image, pair))

    start = list(map(lifted, initial))
    extra = set().union(*(s for _, s in trees)) - set(start)
    assert len(set(start)) == len(start)
    state = start + sorted(extra)
    for i, j in SCHEDULE:
        state[i], state[j] = move(state[i], state[j])
    total = (1 << n) - 1
    assert all(a | b == total for a, b in state[: len(initial)])
    deficit = sum(n - (a | b).bit_count() for a, b in state)
    for step in range(deficit + 1):
        after = next(productive(state), None)
        if after is None:
            break
        state = after
    else:
        raise AssertionError("Move limit exceeded")
    for p in (bp, bq):
        assert p in state
        for dom, edges in trees:
            assert min((part & dom).bit_count() for part in p) >= min(map(len, blocks.values()))
            assert canon(p[0] & dom, p[1] & dom) in edges


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    blocks = {c: [ord(c) - 97] for c in "abcde"}
    trees = [graph_quartet(a, b, blocks) for a, b in SPECS]
    state = sorted(set().union(*(s for u, s in trees)), key=name)
    assert len(state) == 16
    p = canon(mask("abd"), mask("ce"))
    q = canon(mask("abc"), mask("de"))
    initial = state.copy()
    answers = every_order(trees, initial, [p, q])
    check_explorer(trees, answers)
    trace = []
    for k, (i, j) in enumerate(SCHEDULE):
        options = list(moves(state[i], state[j]))
        assert options
        if k == 0:
            options = [v for v in options if p in v]
        if k == 1:
            options = [v for v in options if q in v]
        r, s = options[0]
        trace.append([i, j, name(state[i]), name(state[j]), name(r), name(s)])
        state[i], state[j] = r, s
    assert all(a | b == 31 for a, b in state)
    assert not any(list(moves(a, b)) for a, b in combinations(state, 2))
    strict = {s for s in state if all(supported(s, T) for T in trees)}
    strict |= {canon(1 << i, 31 ^ (1 << i)) for i in range(5)}
    expected = {canon(1 << i, 31 ^ (1 << i)) for i in range(5)} | {p, q}
    assert strict == expected and not compat(p, q)
    # Build a graph for every pattern of block sizes in {1, 2, 3}.
    inflations = 0
    for sizes in product(range(1, 4), repeat=5):
        blocks = {}
        n = 0
        for c, k in zip("abcde", sizes):
            blocks[c] = list(range(n, n + k))
            n += k

        def lift(chars, blocks=blocks):
            return sum(1 << x for c in chars for x in blocks[c])

        bp = canon(lift("abd"), lift("ce"))
        bq = canon(lift("abc"), lift("de"))
        tt = [graph_quartet(a, b, blocks) for a, b in SPECS]
        assert all(supported(s, T) for s in (bp, bq) for T in tt)
        assert not compat(bp, bq)
        assert any(
            bp in z for z in moves(canon(lift("ad"), lift("bc")), canon(lift("ab"), lift("ce")))
        )
        assert any(
            bq in z for z in moves(canon(lift("ac"), lift("bd")), canon(lift("ab"), lift("de")))
        )
        check_lift(initial, tt, blocks, n, bp, bq)
        inflations += 1
    result = {
        "strict_output": sorted(map(name, strict)),
        "internal_outcomes": sorted(sorted(map(name, a)) for a in answers),
        "inflated_profiles_verified": inflations,
    }
    print(json.dumps(result, indent=2))
    return result, trace


if __name__ == "__main__":
    main()
