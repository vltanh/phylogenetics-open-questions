"""Small exact comparisons for the sparse profile algorithm."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product, combinations_with_replacement
from random import Random
from solve import (GAP, metric, exact, score, cover, approximate, expand, guesses,
                   oracle, trial, rounding, allowed, pair, guard_positions, pair_bill)


def optimum(words, d):
    @cache
    def visit(s):
        if not any(s):
            return 0
        vals = []
        for use in product(*((0, 1) if x else (0,) for x in s)):
            if any(use):
                col = [x[0] if bit else GAP for x, bit in zip(s, use)]
                cost = sum(d[a, b] for a, b in combinations(col, 2))
                vals.append(cost + visit(tuple(x[bit:] for x, bit in zip(s, use))))
        return min(vals)
    return visit(tuple(words))


def valid(rows, words):
    assert [w.replace(GAP, "") for w in rows] == list(words)
    assert len(set(map(len, rows))) == 1
    assert all(set(col) != {GAP} for col in zip(*rows))


def all_scripts(tape, word):
    if not tape:
        yield "", (word,)
        return
    for n in range(len(word)+1):
        for use in range(min(1, len(word)-n)+1):
            for x, z in all_scripts(tape[1:], word[n+use:]):
                yield (word[n] if use else GAP)+x, (word[:n],)+z


def routing():
    rng = Random(1988)
    words = ["ab", "aa", "b"]
    d = metric(words)
    for tape in ["ab", "-ab", "a-b", "ab-"]:
        anchor = (tape, ("",)*(len(tape)+1))
        allpaths = [[anchor], *(list(all_scripts(tape, w)) for w in words[1:])]
        for cap in range(2, 7):
            price = {(i, a): rng.randrange(12) for i in range(len(tape)) for a in "ab-"
                     if a != tape[i]}

            def reward(paths):
                return sum(price.get((i, a), 0) for x, _ in paths for i, a in enumerate(x))

            sol = oracle(tape, words, 0, d, price, cap)
            assert sol and sum(pair_bill(anchor, path, d) for path in sol) <= cap
            assert reward(sol) == max(reward(p) for p in product(*allpaths)
                                      if sum(pair_bill(anchor, z, d) for z in p) <= cap)
            valid(expand(sol), words)
        history = []
        for _ in range(4):
            history.append([rng.choice(p) for p in allpaths])
        out = rounding(history, d)
        valid(out, words)
        scores = [score(expand(p), d) for p in product(*zip(*history))]
        assert score(out, d)*len(scores) <= sum(scores)
    # The price oracle faces mutually competing endpoints of repeated letters.
    words = ["aa", "a", "a", "aa"]
    d = metric(words)
    needs = {(0, "-"): F(1, 4), (1, "-"): F(1, 4)}
    out = trial("aa", words, 0, d, needs, 2, F(1, 8))
    valid(out, words)
    assert score(out, d) <= 5
    assert trial("aa", words, 0, d, needs, 1, F(1, 8)) is None
    assert any(t == "-a" and needs == {(0, "a"): F(1, 2)}
               for t, needs in guesses("a", "a-", {0}, 1, F(1, 2)))


def periodic():
    rng = Random(9833)
    for p in range(1, 9):
        x = "".join(rng.choice("abc") for _ in range(p))
        for start in range(p):
            for gap in range(4*p+1):
                y = (x*10)[start:start+2*p+gap]
                assert y == y[p:] + y[-p:]
    for r in (2, 4, 8):
        t = 3
        word = "ab"*600 + "aaaaaabbbb"*30 + "ab"*800
        protected = guard_positions(word, 0, len(word), r, t)
        assert 0 in protected and len(word)-1 in protected
        assert 500 not in protected
    anchor = "ab"*2000
    links = [(anchor, ("",)*(len(anchor)+1))]*8
    starts = allowed(anchor, links, F(1, 8), 1)
    assert len(starts) < len(anchor) and {0, len(anchor)-1} <= starts


def alignments():
    strings = ["", "a", "b", "aa", "ab", "ba"]
    for costs in (None, {x: {y: 0 if x == y else 1 + int({x, y} == {"a", "-"})
                             for y in "ab-"} for x in "ab-"}):
        for group in combinations_with_replacement(strings, 4):
            words = list(group)
            d = metric(words, costs)
            ref = optimum(words, d)
            output = exact(words, d)
            valid(output, words)
            assert score(output, d) == ref
            for h in (1, 2):
                got, additive = cover(words, d, h)
                valid(got, words)
                assert ref <= score(got, d) <= ref+additive
            got = approximate(words, d, F(1, 3))
            valid(got, words)
            assert score(got, d) <= F(4, 3)*ref
    words = ["a"*i+"b"+"a"*(10-i) for i in range(11)]
    d = metric(words)
    assert all(pair(x, y, d)[0] == 2 for x, y in combinations(words, 2))


if __name__ == "__main__":
    periodic()
    routing()
    alignments()
    print("Alignment, budget, private insertion, rounding and periodic checks passed.")
