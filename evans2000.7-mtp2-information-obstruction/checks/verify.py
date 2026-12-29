#!/usr/bin/env python3
"""Independent exact finite checks; no Lean compilation is performed."""
from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
import json
import re

getcontext().prec = 70
ROOT = Path(__file__).resolve().parents[1]


def dec(x: Fraction | int) -> Decimal:
    x = Fraction(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def information(table: list[list[Fraction]]) -> Decimal:
    rows = [sum(row, Fraction()) for row in table]
    cols = [sum((row[j] for row in table), Fraction()) for j in range(len(table[0]))]
    result = Decimal(0)
    for i, row in enumerate(table):
        for j, p in enumerate(row):
            if p:
                result += dec(p) * dec(p / (rows[i] * cols[j])).ln()
    return result


def binary_info(t: Fraction) -> Decimal:
    return dec((1 + t) / 2) * dec(1 + t).ln() + dec((1 - t) / 2) * dec(1 - t).ln()


def verify_finite_laws() -> dict:
    lattice_pairs = 0
    marginal_tables = 0
    profiles = []
    C = dec(Fraction(32, 27)).ln()
    for m in range(1, 8):
        n = m + 1
        size = 2**n
        D = 2**m + 1
        weights = [2 if x in (0, size - 1) else 1 for x in range(size)]
        probs = [Fraction(w, size + 2) for w in weights]
        assert sum(probs) == 1
        assert all(p > 0 for p in probs)
        for x in range(size):
            assert probs[x] == probs[(size - 1) ^ x]
            for i in range(n):
                assert sum(p for y, p in enumerate(probs) if (y >> i) & 1) == Fraction(1, 2)
            # Adjacent transpositions generate every coordinate permutation.
            for i in range(n - 1):
                y = x
                if ((x >> i) & 1) != ((x >> (i + 1)) & 1):
                    y ^= (1 << i) | (1 << (i + 1))
                assert probs[x] == probs[y]
            for y in range(size):
                assert weights[x] * weights[y] <= weights[x & y] * weights[x | y]
                lattice_pairs += 1

        # Root is the least-significant bit; observations are the other bits.
        joint = [[probs[(y << 1) | x] for y in range(2**m)] for x in range(2)]
        joint_I = information(joint)
        assert abs(joint_I - C / Decimal(D)) < Decimal('1e-60')
        singles = []
        for j in range(1, n):
            pair = [[Fraction() for _ in range(2)] for _ in range(2)]
            for x, p in enumerate(probs):
                pair[x & 1][(x >> j) & 1] += p
            for a in range(2):
                for b in range(2):
                    expected = Fraction(D + 1 if a == b else D - 1, 4 * D)
                    assert pair[a][b] == expected
            I = information(pair)
            assert abs(I - binary_info(Fraction(1, D))) < Decimal('1e-60')
            assert Decimal(0) < I <= dec(Fraction(1, D**2))
            singles.append(I)
            marginal_tables += 1
        ratio = joint_I / sum(singles)
        assert ratio >= dec(Fraction(5 * D, 32 * m))
        profiles.append({'observations': m, 'joint_information_nats': str(joint_I),
                         'individual_information_nats': str(singles[0]),
                         'joint_over_sum': str(ratio)})

    # This integer inequality, rather than decimal arithmetic, proves the sign.
    left, right = 3**51, 2**46 * 5**15
    assert left > right
    gap = (Decimal(51) * Decimal(3).ln() - Decimal(46) * Decimal(2).ln()
           - Decimal(15) * Decimal(5).ln()) / Decimal(9)
    assert abs(gap - (Decimal(profiles[2]['joint_information_nats'])
                      - 3 * Decimal(profiles[2]['individual_information_nats']))) < Decimal('1e-60')
    return {'lattice_pair_checks': lattice_pairs, 'coordinate_marginal_tables': marginal_tables,
            'integer_certificate': {'left': left, 'right': right, 'strictly_greater': True},
            'four_bit_gap_nats': str(gap), 'profiles': profiles}


def verify_package() -> dict:
    lean = ROOT / 'lean'
    challenge = lean / 'palomar/MTP2Information/Challenge.lean'
    solution = lean / 'palomar/MTP2Information/Solution.lean'
    defs = (lean / 'MTP2Information/Defs.lean').read_text()
    c = challenge.read_text()
    s = solution.read_text()

    def shared(t: str) -> str:
        return t.split('-- BEGIN SHARED DEFINITIONS', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]

    assert shared(defs) == shared(c)
    assert 'import MTP2Information.' not in c
    cfg = json.loads((challenge.parent / 'comparator.json').read_text())
    names = [name.rsplit('.', 1)[1] for name in cfg['theorem_names']]
    for name in names:
        pattern = r'theorem ' + re.escape(name) + r'\b[\s\S]*?(?= := by)'
        assert re.search(pattern, c).group(0) == re.search(pattern, s).group(0)
    assert len(re.findall(r'^\s*sorry\s*$', c, re.M)) == len(names) == 6
    for p in lean.rglob('*.lean'):
        if p == challenge:
            continue
        text = p.read_text()
        assert not re.search(r'^\s*(?:axiom|constant|opaque)\s', text, re.M), p
        assert not re.search(r'^\s*(?:sorry|admit)\s*$', text, re.M), p
    manifest = json.loads((lean / 'lake-manifest.json').read_text())
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    return {'independent_challenge': True, 'matching_statement_count': len(names),
            'deliberate_challenge_placeholders': len(names),
            'proof_development_placeholders': 0, 'lean_compilation': 'NOT RUN',
            'kernel_check': 'NOT RUN', 'comparator': 'NOT RUN'}


def main() -> None:
    result = {'finite_mathematical_checks': verify_finite_laws(), 'source_package_checks': verify_package()}
    (ROOT / 'audit/check-results.json').write_text(json.dumps(result, indent=2) + '\n')
    print('Exact lattice checks:', result['finite_mathematical_checks']['lattice_pair_checks'])
    print('Exact coordinate marginal tables:', result['finite_mathematical_checks']['coordinate_marginal_tables'])
    print('Four-bit integer certificate: PASS')
    print('Independent Challenge and matching six Solution signatures: PASS')
    print('Lean compilation / kernel / Comparator: NOT RUN')


if __name__ == '__main__':
    main()
