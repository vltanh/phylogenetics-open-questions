#!/usr/bin/env python3
"""Reproduce the synthetic checks in exact rational arithmetic."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, prod
from pathlib import Path
import argparse
import json


def normalize(values):
    total = sum(values)
    return tuple(value / total for value in values)


def update(weights, evidence):
    return normalize(tuple(w * z for w, z in zip(weights, evidence, strict=True)))


def tv(p, q):
    return sum(abs(a - b) for a, b in zip(p, q, strict=True)) / 2


def mix(weights, rows):
    return tuple(sum(w * x for w, x in zip(weights, col, strict=True)) for col in zip(*rows))


def word_probability(row, word):
    return prod(p[x] for p, x in zip(row, word, strict=True))


def trio(topology, match):
    return tuple(match if i == topology else (1 - match) / 2 for i in range(3))


def composition_weights(size, total, minimum=0):
    for first in range(minimum, total + 1):
        if size == 1:
            if first == total:
                yield (first,)
        else:
            for tail in composition_weights(size - 1, total - first, minimum):
                yield (first,) + tail


def verify_reweighting():
    weights = [tuple(F(i, 4) for i in cs) for cs in composition_weights(3, 4)]
    rows = [(F(i, 2), 1 - F(i, 2)) for i in range(3)]
    evidence = (F(3, 7), F(4, 7), F(6, 7))
    tests = equality_cases = 0
    for p, r, conditional in product(weights, product(range(3), repeat=3), product(rows, repeat=3)):
        w = update(p, evidence)
        c = sum(a * b for a, b in zip(w, r, strict=True))
        if c == 0:
            continue
        new_prior = normalize(tuple(a * b for a, b in zip(p, r, strict=True)))
        v = update(new_prior, evidence)
        assert v == update(w, r)
        assert update(normalize(tuple(a / b for a, b in zip(v, evidence, strict=True))), evidence) == v
        old_gene = mix(w, conditional)
        new_gene = mix(v, conditional)
        changes = tuple(v_i - w_i for v_i, w_i in zip(v, w, strict=True))
        assert tuple(b - a for a, b in zip(old_gene, new_gene, strict=True)) == mix(changes, conditional)
        same_sign = True
        for x in range(2):
            signs = {r[s] > c for s in range(3) if w[s] * conditional[s][x] > 0 and r[s] != c}
            same_sign &= len(signs) <= 1
        species_tv = tv(v, w)
        gene_tv = tv(new_gene, old_gene)
        assert gene_tv <= species_tv
        assert (gene_tv == species_tv) == same_sign
        tests += 1
        equality_cases += same_sign
    return tests, equality_cases


def verify_matching():
    rows = tuple(tuple(trio((s + j) % 3, F(6 + (s + 2 * j) % 5, 12)) for j in range(3))
                 for s in range(4))
    words = list(product(range(3), repeat=3))
    products = [tuple(word_probability(row, word) for word in words) for row in rows]
    w = (F(1, 2), F(1, 4), F(1, 8), F(1, 8))
    v = (F(1, 8), F(1, 4), F(1, 8), F(1, 2))
    gene_tv = tv(mix(v, products), mix(w, products))
    checks = 0
    for s in range(4):
        for loci in permutations(range(3)):
            tests = []
            for t, j in zip((t for t in range(4) if t != s), loci, strict=True):
                p, q = rows[s][j], rows[t][j]
                event = {x for x in range(3) if p[x] > q[x]}
                delta = tv(p, q)
                if delta == 0:
                    break
                tests.append((j, event, sum(q[x] for x in event), delta))
            if len(tests) != 3:
                continue
            contrast = [prod(int(word[j] in event) - center for j, event, center, _ in tests)
                        for word in words]
            scale = prod(delta for _, _, _, delta in tests)
            assert all(abs(value) <= 1 for value in contrast)
            for t, probabilities in enumerate(products):
                expected = sum(p * value for p, value in zip(probabilities, contrast, strict=True))
                assert expected == (scale if s == t else 0)
            assert abs(v[s] - w[s]) <= 2 * gene_tv / scale
            checks += 1
    return checks


def verify_sharpness():
    checks = 0
    for d in range(2, 9):
        q = [F(1, 2) + F(i + 1, 2 * (d + 1)) for i in range(d)]
        p = [value / (2 - value) for value in q]
        assert all(F(1, 3) < value < 1 for value in p)
        emission = (F(2, 3), F(1, 3), F(1, 3))
        conditional = [update(trio(0, value), emission) for value in p]
        assert all(vector[0] == value for vector, value in zip(conditional, q, strict=True))
        w = (F(1, d),) * d
        z = [(-1) ** i * comb(d - 1, i) for i in range(d)]
        v = tuple(F(1, d) + F(delta, 2 * d * max(map(abs, z))) for delta in z)
        assert w != v and sum(v) == 1 and min(v) > 0
        for length in range(d - 1):
            for word in product(range(3), repeat=length):
                values = [prod(row[x] for x in word) for row in conditional]
                assert sum(a * y for a, y in zip(w, values, strict=True)) == sum(
                    b * y for b, y in zip(v, values, strict=True))
                checks += 1
        assert sum((b - a) * y ** (d - 1) for a, b, y in zip(w, v, q, strict=True)) != 0
    return checks


def verify_decoder():
    rows = [(F(25, 26), F(1, 26)), (F(1, 26), F(25, 26))]
    assert rows[0][0] * rows[1][0] == F(5, 26) ** 2
    assert rows[0][1] * rows[1][1] == F(5, 26) ** 2
    weights = [(F(i, 8), F(8 - i, 8)) for i in range(9)]
    checks = informative_bounds = 0
    for length in range(1, 9):
        words = list(product(range(2), repeat=length))
        products = [tuple(prod(row[x] for x in word) for word in words) for row in rows]
        bound = F(5, 13) ** length
        errors = [sum(p_s for p_s, p_t in zip(products[s], products[1 - s], strict=True)
                      if p_t > p_s or (p_t == p_s and s == 1)) for s in range(2)]
        assert max(errors) <= bound
        for w, v in product(weights, repeat=2):
            scale = tv(v, w)
            loss = scale - tv(mix(v, products), mix(w, products))
            assert 0 <= loss <= 2 * bound * scale
            checks += 1
            informative_bounds += (scale > 0 and 2 * bound < 1)
    return checks, informative_bounds


def verify_example():
    topologies = (0, 0, 1, 2)
    gene = [trio(t, p) for t, p in zip(topologies, (F(1, 2), F(2, 3), F(2, 3), F(2, 3)), strict=True)]
    emission = (F(2, 3), F(1, 3), F(1, 3))
    conditional = [update(p, emission) for p in gene]
    evidence = tuple(sum(a * b for a, b in zip(p, emission, strict=True)) ** 2 for p in gene)
    w = tuple(F(i, 1000) for i in (304, 50, 333, 313))
    v = tuple(F(i, 1000) for i in (196, 130, 347, 327))
    species_masses = []
    for weights in (w, v):
        prior = normalize(tuple(x / z for x, z in zip(weights, evidence, strict=True)))
        assert min(prior) > 0 and sum(prior) == 1 and update(prior, evidence) == weights
        species_masses.append(tuple(sum(weights[s] for s in range(4) if topologies[s] == x)
                                    for x in range(3)))
    assert species_masses[0][0] > max(species_masses[0][1:])
    assert species_masses[1][1] > max(species_masses[1][0], species_masses[1][2])
    assert mix(w, conditional) == mix(v, conditional)
    pair_laws = [tuple(p[x] * p[y] for x, y in product(range(3), repeat=2)) for p in conditional]
    before, after = mix(w, pair_laws), mix(v, pair_laws)
    assert sum(before) == sum(after) == 1
    assert after[0] - before[0] == F(24, 4375)
    return {"species_masses": [[str(x) for x in row] for row in species_masses],
            "single_locus_marginal": [str(x) for x in mix(w, conditional)],
            "aa_difference": str(after[0] - before[0]), "joint_tv": str(tv(before, after))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write results.json")
    args = parser.parse_args()
    reweighting, equality = verify_reweighting()
    decoder, informative = verify_decoder()
    result = {
        "reweighting_cases": reweighting,
        "tv_equality_cases": equality,
        "matching_cases": verify_matching(),
        "sharpness_joint_outcomes": verify_sharpness(),
        "decoder_cases": decoder,
        "nontrivial_decoder_bounds": informative,
        "example": verify_example(),
    }
    result_text = json.dumps(result, indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    if args.write:
        path.write_text(result_text)
    else:
        assert path.read_text() == result_text
    print(result_text, end="")


if __name__ == "__main__":
    main()
