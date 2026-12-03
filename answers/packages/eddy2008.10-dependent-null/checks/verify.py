"""Independent enumeration of type counts, score tails and model probabilities."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from math import comb
from pathlib import Path
import subprocess
import sys

from calibrate import Automaton, Tables, WordType, calibrate, dot, local_profile, read_null


def words(n):
    return tuple("".join(x) for x in product("AC", repeat=n))


def signature(word, order):
    return word[:order], tuple(sorted(Counter(word[i:i+order+1]
                                             for i in range(len(word)-order)).items()))


def classes(n, order):
    groups = defaultdict(list)
    for word in words(n):
        groups[signature(word, order)].append(word)
    return groups.values()


def check_counts():
    cases = 0
    for n, order in product(range(8), range(4)):
        for group in classes(n, order):
            partition = WordType(group[0], order)
            assert partition.cached_count(partition.start) == len(group)
            nodes = [(partition.prefix, partition.start)]
            for prefix, state in nodes:
                direct = sum(word.startswith(prefix) for word in group)
                assert partition.cached_count(state) == direct
                for symbol, child, count in partition.cached_children(state):
                    assert count == sum(w.startswith(prefix + symbol) for w in group)
                    nodes.append((prefix + symbol, child))
                cases += 1
    return cases


def conditional_direct(word, group, h, r):
    hr = h.score(word)
    rr = r.score(word) if r else Q(1)
    passing, total_r, total_h = 0, 0, 0
    for y in group:
        hy, ry = h.score(y), r.score(y) if r else Q(1)
        total_r += ry
        total_h += hy
        if hy * rr >= hr * ry:
            passing += ry
    return passing / total_r, hr * total_r / (rr * total_h)


def check_calibration():
    alt = local_profile("ACA", "AC")
    other = Automaton([Q(2, 5), Q(3, 5)], [1, Q(3, 4)],
                      {"A": [[Q(1, 4), Q(1, 10)], [Q(1, 3), Q(1, 5)]],
                       "C": [[Q(1, 3), Q(1, 4)], [Q(1, 10), Q(1, 7)]]})
    regime = read_null(Path(__file__).with_name("background.json"))
    random_null = Automaton([1], [1], {"A": [[Q(1, 2)]], "C": [[Q(1, 2)]]})
    cases, intervals = 0, 0
    for n in range(7):
        population = words(n)
        assert sum(regime.score(y) for y in population) == 1
        scopes = [(k, False, list(classes(n, k))) for k in (0, 1, 2)] + [(0, True, [population])]
        for order, unconditioned, groups in scopes:
            for group in groups:
                for h, r in ((alt, None), (other, regime)):
                    for word in group:
                        p, e = conditional_direct(word, group, h, r)
                        opts = {"tight": (cases % 2 == 0), "e_value": True,
                                "unconditioned": unconditioned}
                        exact = calibrate(word, order, h, r, **opts)
                        assert (exact.lower, exact.upper, exact.e_value) == (p, p, e)
                        if len(group) > 1:
                            for limit in (0, 2, 5):
                                cert = calibrate(word, order, h, r, budget=limit, **opts)
                                assert cert.lower <= p <= cert.upper
                                assert cert.evaluated <= limit
                                intervals += 1
                        cases += 1
    for group in classes(7, 1):
        weights = {x: regime.score(x) for x in group}
        mass = sum(weights.values())
        tails = {x: conditional_direct(x, group, alt, regime)[0] for x in group}
        for level in set(tails.values()):
            assert sum(weights[x] for x in group if tails[x] <= level) <= level * mass
    left, right = "AACAC", "ACAAC"
    assert signature(left, 1) == signature(right, 1)
    assert regime.score(left) != regime.score(right)
    assert random_null.score(left) == random_null.score(right)
    return cases, intervals, (regime.score(left), regime.score(right))


def check_tight_envelopes():
    h = local_profile("ACA", "AC")
    group = next(group for group in classes(8, 1) if len(group) >= 6)
    partition = WordType(group[0], 1)
    rows = Tables(partition, h)
    nodes = [(partition.prefix, partition.start)]
    for word, state in nodes:
        prefix = h.forward(word)
        mass = rows.suffix(state).total
        direct = [h.score(x) for x in group if x.startswith(word)]
        assert dot(prefix, mass) == sum(direct)
        lo, hi = rows.bounds(state, prefix, tight=True)
        weak_lo, weak_hi = rows.bounds(state, prefix, tight=False)
        assert weak_lo <= lo <= min(direct) <= max(direct) <= hi <= weak_hi
        nodes.extend((word + a, child) for a, child, _ in partition.cached_children(state))


def check_alternation():
    h = Automaton([Q(1, 2), Q(1, 2)], [1, 1],
                  {"A": [[0, 1], [0, 0]], "C": [[0, 0], [1, 0]]})
    markov = Automaton([Q(1, 2), Q(1, 2)], [1, 1],
                       {"A": [[Q(1, 10), Q(9, 10)], [0, 0]],
                        "C": [[0, 0], [Q(9, 10), Q(1, 10)]]})
    for m in range(2, 8):
        word = "AC" * m
        assert calibrate(word, 0, h, unconditioned=True).upper == Q(2, 2**(2*m))
        assert calibrate(word, 0, h).upper == Q(2, comb(2*m, m))
        assert calibrate(word, 1, h, budget=1, tight=True).upper == 1
        assert calibrate(word, 0, h, markov, unconditioned=True).upper == Q(9, 10)**(2*m-1)
        assert calibrate(word, 1, h, markov, tight=True).upper == 1


def check_cli():
    script = Path(__file__).with_name("calibrate.py")
    bg = script.with_name("background.json")
    raw = subprocess.run([sys.executable, str(script), "CAACCAAC", "--motif", "CAA",
                          "--alphabet", "AC", "--null", str(bg), "--e-value", "--tight"],
                         check=True, capture_output=True, text=True)
    result = json.loads(raw.stdout)
    assert result["p_lower"] == result["p_upper"] == "34035891148/162792977359"


if __name__ == "__main__":
    print(f"Checked {check_counts()} directed Euler completion counts against enumeration")
    cases, intervals, pair = check_calibration()
    print(f"Checked {cases} exact tails and conditional e-values, and {intervals} budget intervals")
    print(f"Distinct hidden-regime weights for AACAC and ACAAC in one type: {pair}")
    check_tight_envelopes()
    check_alternation()
    check_cli()
    print("Checked suffix envelopes, alternating null inflation and the exact CLI")
