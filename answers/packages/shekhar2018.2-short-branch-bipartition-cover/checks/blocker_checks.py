#!/usr/bin/env python3
"""Independent exact checks for the positive-minimum-length strengthening.

No MSC simulator or Lean execution is used. Bit arrays are enumerated literally;
wrong-pair exclusion is checked on the existing literal Kingman genealogy generator.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import importlib.util
import json

spec = importlib.util.spec_from_file_location("cover_checks", Path(__file__).with_name("verify.py"))
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
counts = {}

def count(key, amount=1):
    counts[key] = counts.get(key, 0) + amount


def check_bit_arrays():
    for q in [F(0), F(1, 7), F(1, 3), F(2, 3), F(1)]:
        for k in range(5):
            for blocks in range(5):
                if k * blocks > 12:
                    continue
                total = F(0)
                failure = F(0)
                for bits in product((False, True), repeat=k * blocks):
                    weight = prod((q if bit else 1-q for bit in bits), start=F(1))
                    total += weight
                    if any(all(bits[i*k:(i+1)*k]) for i in range(blocks)):
                        failure += weight
                assert total == 1
                assert failure == 1 - (1-q**k)**blocks
                count("literal_bit_array_laws")


def check_local_probabilities():
    # u and v stand for the exact probabilities exp(-f) and exp(-3h).
    for u in [F(i, 17) for i in range(1, 17)]:
        for v in [F(i, 19) for i in range(1, 19)]:
            # Early AB; no stem merger; AB, AC, BC as the first stem pair.
            outcomes = [("early_ab", 1-u), ("none", u*v)]
            outcomes += [(pair, u*(1-v)/3) for pair in ("ab", "ac", "bc")]
            assert sum(weight for _, weight in outcomes) == 1
            bad = sum(weight for pair, weight in outcomes if pair in ("ac", "bc"))
            assert bad == F(2, 3)*u*(1-v)
            assert 0 < bad < 1
            if v <= F(1, 2):
                assert bad >= u/3
            count("exact_triple_event_laws")


def check_literal_genealogies():
    for n in range(4, 8):
        full = (1 << n)-1
        for _, _, clades in old.trees(full):
            splits = {min(clade, full ^ clade) for clade in clades
                      if 1 < clade.bit_count() < n-1}
            for a, b, c in combinations(range(n), 3):
                ab, ac, bc = (1 << a) | (1 << b), (1 << a) | (1 << c), (1 << b) | (1 << c)
                if ac in clades or bc in clades:
                    assert min(ab, full ^ ab) not in splits
                    count("literal_wrong_pair_exclusions")


if __name__ == "__main__":
    check_bit_arrays()
    check_local_probabilities()
    check_literal_genealogies()
    print(json.dumps({"status": "passed", "checks": counts, "method": "exact Python enumeration"}, indent=2))
