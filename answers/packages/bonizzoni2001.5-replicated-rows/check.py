"""Independent recurrences and exhaustive tests for the guide certificates."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product

from guide import align, ambiguity, expand, merge, metric, solve, split

LINE = {u: {v: abs(i-j) for j, v in enumerate("-ab")} for i, u in enumerate("-ab")}
WORDS = ["", "a", "b", "aa", "ab", "ba", "bb"]


def oracle(words, d):
    k = len(words)
    moves = list(product((0, 1), repeat=k))[1:]

    @lru_cache(None)
    def visit(pos):
        if not any(pos):
            return 0
        choices = []
        for m in moves:
            if any(a < b for a, b in zip(pos, m)):
                continue
            col = [w[z-1] if b else "-" for w, z, b in zip(words, pos, m)]
            prior = tuple(a-b for a, b in zip(pos, m))
            choices.append(visit(prior) + sum(d(x, y) for x in col for y in col))
        return min(choices)

    return visit(tuple(map(len, words)))


def paths(words):
    if not any(words):
        yield [""] * len(words)
        return
    for take in product(*[(False, True) if w else (False,) for w in words]):
        if any(take):
            prior = [w[1:] if t else w for w, t in zip(words, take)]
            for rest in paths(prior):
                yield [(w[0] if t else "-") + r for w, t, r in zip(words, take, rest)]


def dist(a, b, d):
    assert len(a) == len(b)
    return sum(d(x, y) for x, y in zip(a, b))


def projected(*rows):
    return [col for col in zip(*rows) if any(c != "-" for c in col)]


def check_scripts(d):
    for a, b in product(WORDS, repeat=2):
        opt, P = align([a], b, d)
        ga, gb = expand(a, P)
        assert opt == oracle([a, b], d)/2
        for penalty in (0, F(3, 2), 2):
            values = []
            for u, v in paths([a, b]):
                y, slots = split(u, v)
                delta = dist(P[0], y, d)
                for s, t in zip(P[1], slots):
                    delta += F(oracle([s, t], d), 2)
                values.append(delta - penalty*(dist(u, v, d)-opt))
            assert max(values) == ambiguity(a, b, P, opt, penalty, d)
        scripts = []
        for w in ["", "a", "ba"]:
            val, x = align([ga, gb], w, d)
            assert val == min(dist(u, z, d)+dist(v, z, d)
                              for u, v, z in paths([a, b, w])
                              if projected(u, v) == list(zip(ga, gb)))
            scripts.append(x)
        # Include both guide rows as prescribed extensions.
        fixed = [(g, [""]*(len(g)+1)) for g in (ga, gb)]
        u, v, *rest = merge(fixed + scripts)
        for z, x in zip(rest, scripts):
            assert projected(u, v, z) == list(zip(expand(ga, x)[0], *expand(gb, x)))


def check_bounds(costs):
    _, d = metric(WORDS, costs)
    check_scripts(d)
    for group in combinations_with_replacement(WORDS, 3):
        words = list(group)
        if words[1] == "a":
            words.append("a")
        k = len(words)
        sol = solve(words, costs)
        rows = sol["alignment"]
        assert len(set(map(len, rows))) == 1
        assert [r.replace("-", "") for r in rows] == words
        score = F(sum(dist(u, v, d) for u in rows for v in rows), k*k)
        opt = F(oracle(words, d), k*k)
        assert score == sol["score"]
        assert sol["lower"] <= opt <= score <= sol["ratio"]*opt
        if opt:
            W = sol["lower"]
            bounds = sol["bounds"]
            assert score <= W*min(bounds[a] for a in ("density", "frequency", "profile"))
            assert score + sol["stable"] <= 2*opt + 2*(opt-W)
            assert bounds["frequency"] <= 2-sum(F(words.count(w), k)**2 for w in set(words))


if __name__ == "__main__":
    for table in (None, LINE):
        check_bounds(table)
    pad = "x" * 6
    spaced = [pad.join(pair) for pair in product("ab", repeat=2)]
    solution = solve(spaced)
    assert solution["stable"] == solution["lower"]/4
    print("Projection, ambiguity, alignment and certificate checks passed.")
