#!/usr/bin/env python3
"""Independent finite checks for the four-taxon calculations."""

from fractions import Fraction as F
from itertools import product
from math import prod
import json
from pathlib import Path
import re

TAXA = range(4)
QUARTETS = range(3)
D = 3
INTERNAL_ROOT = 4
MATES = ((1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
PATTERNS = tuple(product((0, 1), repeat=4))


def candidate_triple(q, root, omit, inner, stem):
    """Outside leaf and exponential of minus the induced length."""
    if root == INTERNAL_ROOT:
        same_side_as_a = omit in (0, MATES[q][0])
        return MATES[q][omit], stem if same_side_as_a else inner
    if root == omit:
        return MATES[q][root], inner
    return root, stem * inner if MATES[q][root] == omit else stem


def mp_triplet(outside, q, omit):
    observed_outside = MATES[q][D] if omit == D else D
    label, exponential = outside
    return 1 - F(2, 3) * exponential if label == observed_outside else exponential / 3


def unrooted_site_law(q, flips):
    law = dict.fromkeys(PATTERNS, F(0))
    for root, *edge_flips in product((0, 1), repeat=6):
        pattern = tuple(
            root ^ edge_flips[i] ^ (edge_flips[4] if i not in (0, MATES[q][0]) else 0)
            for i in TAXA
        )
        law[pattern] += prod(p if bit else 1 - p for p, bit in zip(flips, edge_flips)) / 2
    return law


def rooted_site_law(flips):
    law = dict.fromkeys(PATTERNS, F(0))
    for root, *edge_flips in product((0, 1), repeat=7):
        w = root ^ edge_flips[5]
        v = w ^ edge_flips[4]
        pattern = (v ^ edge_flips[0], v ^ edge_flips[1], w ^ edge_flips[2], root ^ edge_flips[3])
        law[pattern] += prod(p if bit else 1 - p for p, bit in zip(flips, edge_flips)) / 2
    return law


def check_rooting():
    grid = (F(0), F(1, 13), F(1, 7), F(2, 5))
    for left, right in product(grid, repeat=2):
        rooted = (F(1, 5), F(2, 7), F(1, 3), left, F(3, 11), right)
        merged = left + right - 2 * left * right
        assert rooted_site_law(rooted) == unrooted_site_law(0, (*rooted[:3], merged, rooted[4]))
    for q, root in product(QUARTETS, range(5)):
        outside = [candidate_triple(q, root, k, F(1, 3), F(1, 2))[0] for k in TAXA if k != D]
        assert all(x == D for x in outside) == (root == D)
    print("16 exact root subdivisions and all 15 rooted candidates checked")


def check_single_site_ml():
    # The one-site likelihood is separately affine in the five edge flips.
    # Therefore its maximum on the cube occurs at one of these corners.
    corners = tuple(product((F(0), F(1, 2)), repeat=5))
    by_quartet = [[unrooted_site_law(q, flips) for flips in corners] for q in QUARTETS]
    winners = {}
    for pattern in PATTERNS:
        fits = [max(law[pattern] for law in models) for models in by_quartet]
        tied = [q for q in QUARTETS if fits[q] == max(fits)]
        if sum(pattern) == 2:
            expected = next(q for q in QUARTETS if pattern[0] == pattern[MATES[q][0]])
            assert tied == [expected]
        else:
            assert tied == list(QUARTETS)
        winners[pattern] = tied
    for denominator in (7, 8, 11, 20, 200):
        rho = F(1, denominator)
        law = unrooted_site_law(0, (rho, rho**3, rho, rho**3, rho**3))
        modal_mass = [
            sum(law[x] / len(winners[x]) for x in PATTERNS if q in winners[x])
            for q in QUARTETS
        ]
        assert sum(modal_mass) == 1
        assert modal_mass[1] > max(modal_mass[0], modal_mass[2])
    print("16 site patterns, their exact CFN ML ties, and 5 Felsenstein laws checked")


def mp_profile(matching, total):
    u = max(F(1, 3), F(matching, total))
    return u**matching * ((1 - u) / 2)**(total - matching)


def check_empirical_modes():
    checked = 0
    for total in range(1, 25):
        for count0 in range(total + 1):
            for count1 in range(total + 1 - count0):
                counts = (count0, count1, total - count0 - count1)
                mode = max(QUARTETS, key=lambda q: counts[q])
                if counts.count(counts[mode]) != 1:
                    continue
                frequencies = tuple(F(c, total) for c in counts)
                pairs = tuple((i, j) for i in TAXA for j in TAXA if i < j)
                distances = {
                    (i, j): 2 - next(frequencies[q] for q in QUARTETS if MATES[q][i] == j)
                    for i, j in pairs
                }
                row_sums = {i: sum(d for pair, d in distances.items() if i in pair) for i in TAXA}
                assert all(row == 5 for row in row_sums.values())
                criterion = {pair: 2 * d - sum(row_sums[i] for i in pair) for pair, d in distances.items()}
                best = set(pair for pair in pairs if criterion[pair] == min(criterion.values()))
                assert best == {pair for pair in pairs if MATES[mode][pair[0]] == pair[1]}
                fits = [mp_profile(c, total) for c in counts]
                assert all(fits[mode] > fits[q] for q in QUARTETS if mode != q)
                # For a constrained outgroup, nonzero lengths order the ingroup fits
                # in exactly the same way, with identical outgroup factors.
                common_outgroup = []
                for q in QUARTETS:
                    factors = [
                        mp_triplet(candidate_triple(q, D, k, F(1, 3), F(1, 100)), q, k)
                        for k in TAXA if k != D
                    ]
                    common_outgroup.append(prod(factors))
                assert len(set(common_outgroup)) == 1
                checked += 1
    print(f"{checked} empirical frequency triples checked for NJst and MP-EST")


def check_sharpness():
    for denominator in range(2, 40):
        for numerator in range(1, denominator):
            surv = F(numerator, denominator)
            true = (1 - 2 * surv / 3, surv / 3, surv / 3)
            gap = 1 - surv
            moved = gap / 2
            assert true[0] - moved == true[1] + moved > true[2]
            extra = gap / 4
            assert 0 <= true[0] - moved - extra < true[1] + moved + extra <= 1
    print("741 exact shifted quartet laws checked at and above the margin threshold")


def check_statement_alignment():
    base = Path(__file__).resolve().parents[1] / "lean"
    standalone = base / "palomar" / "ShortLocusSummary"
    comparator = json.loads((standalone / "comparator.json").read_text())
    pattern = r"^theorem (\w+)([\s\S]*?)(?= :=\n?\s*(?:by|\w))"
    proof_dir = base / "ShortLocusSummary"
    statements = {}
    for path in proof_dir.glob("*.lean"):
        code = path.read_text()
        assert not re.search(r"^\s*(sorry|admit|axiom)\b", code, re.M)
        statements.update(re.findall(pattern, code, re.M))
    challenge = dict(re.findall(pattern, (standalone / "Challenge.lean").read_text(), re.M))
    assert challenge == {name: statements[name] for name in challenge}
    assert list(challenge) == [name.rsplit(".", 1)[1] for name in comparator["theorem_names"]]
    solution = (standalone / "Solution.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b", solution)
    manifest = json.loads((base / "lake-manifest.json").read_text())
    mathlib = next(dep for dep in manifest["packages"] if dep["name"] == "mathlib")
    assert mathlib["rev"] == mathlib["inputRev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    print(f"{len(challenge)} Lean statement texts and the Mathlib pin match")


if __name__ == "__main__":
    check_rooting()
    check_single_site_ml()
    check_empirical_modes()
    check_sharpness()
    check_statement_alignment()
