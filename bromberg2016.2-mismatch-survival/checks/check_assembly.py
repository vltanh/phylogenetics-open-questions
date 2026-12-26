#!/usr/bin/env python3
"""Exact independent check of the direct raw-string proof assembly; no Lean invocation."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from pathlib import Path
import json
import math

PAIRS = tuple(product(range(2), repeat=2))


def nested_word(word):
    return None if not word else (word[-1], nested_word(word[:-1]))


def recursive_mask(world, suffix, m, offset):
    if m == 0:
        return frozenset()
    (x, y), previous = world
    target = y if offset == 0 else suffix[offset - 1][1]
    prefix = recursive_mask(previous, [(x, y)] + suffix, m - 1, offset)
    return prefix if x == target else prefix | {m - 1}


def site_mass(i, pair, paired):
    p = Q(2, 3) if paired else (Q(1, 4), Q(2, 3), Q(3, 4), Q(1, 3))[i % 4]
    return p / 2 if pair[0] == pair[1] else (1 - p) / 2


def main():
    cases = assignments = patterns = exits = 0
    for m in range(1, 6):
        for offset in range(4):
            tails = [()] if offset == 0 else list(product(PAIRS, repeat=offset))
            if offset == 3:
                tails = [tails[i] for i in (0, 17, 42, 63)]
            for tail in tails:
                cases += 1
                masses = defaultdict(Q)
                exit_mass = [Q(0) for _ in range(m)]
                total = Q(0)
                for word in product(PAIRS, repeat=m):
                    assignments += 1
                    whole = word + tail
                    raw = nested_word(word)
                    mask = recursive_mask(raw, list(tail), m, offset)
                    direct = frozenset(i for i in range(m)
                                       if whole[i][0] != whole[i + offset][1])
                    assert mask == direct
                    mass = math.prod(site_mass(i, pair, offset == 0)
                                     for i, pair in enumerate(word))
                    assert mass >= 0
                    total += mass
                    masses[mask] += mass
                    previous = recursive_mask(raw[1], [raw[0]] + list(tail), m - 1, offset)
                    assert previous == (direct - {m - 1})
                    for r in range(m):
                        actual = int(len(previous) <= r) - int(len(mask) <= r)
                        direct_exit = int(len(direct - {m - 1}) <= r) - int(len(direct) <= r)
                        assert actual == direct_exit
                        exit_mass[r] += mass * actual
                assert total == 1
                p = Q(2, 3) if offset == 0 else Q(1, 2)
                for bits in product((False, True), repeat=m):
                    pattern = frozenset(i for i, b in enumerate(bits) if b)
                    assert masses[pattern] == p ** (m - len(pattern)) * (1 - p) ** len(pattern)
                    patterns += 1
                for r, observed in enumerate(exit_mass):
                    n = m - 1 - r
                    expected = math.comb(n + r, r) * (1 - p) ** (r + 1) * p ** n
                    assert observed == expected
                    exits += 1
    result = dict(result="PASS", exact_arithmetic="fractions.Fraction",
                  suffix_conditioned_models=cases, complete_raw_assignments=assignments,
                  mismatch_pattern_probabilities=patterns, same_world_survival_exits=exits,
                  checks=["recursive and ordinary sequence-coordinate mismatch sets agree",
                          "prefix and full indicators use the same raw sampled sequence",
                          "original site-product masses are nonnegative and sum to one",
                          "all mismatch masks obey the exact product law",
                          "all checked exits equal the binomial prefix law"],
                  lean_compilation="not run")
    Path(__file__).with_name("assembly-verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
