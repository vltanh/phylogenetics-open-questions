#!/usr/bin/env python3
"""Independent finite arithmetic checks; the infinite theorems are in Lean/source."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from design import raw_law, law, counts, count_law, solve, build_lp, certify


def main():
    report = {}
    grid = tuple(F(k, 8) for k in range(5))
    checked = 0
    for p in product(grid, repeat=5):
        ps = law(p)
        assert ps == raw_law(p)
        assert min(ps) >= 0 and sum(ps) == 1
        x, y, z = ps[1:]
        assert x+2*y+z <= F(1, 2)
        assert y*y+2*y*(x+z) <= F(1, 12)
        checked += 1
    report['raw_spin_polynomial_grid_cases'] = checked
    corners = list(product((F(0), F(1, 2)), repeat=5))
    risks = [ps[2]**2+2*ps[2]*(ps[1]+ps[3]) for ps in map(raw_law, corners)]
    assert max(risks) == F(5, 64)
    witness = (F(0), F(1, 2), F(0), F(1, 2), F(1, 3))
    ps = raw_law(witness)
    assert ps == (F(2, 3), F(1, 12), F(1, 6), F(1, 12))
    assert ps[2]**2+2*ps[2]*(ps[1]+ps[3]) == F(1, 12)
    report['corner_and_attainment_cases'] = 33
    slopes = []
    for j in range(5):
        maxslope = F(0)
        for p in corners:
            pp = list(p)
            pp[j] = F(0)
            a = raw_law(pp)
            pp[j] = F(1, 2)
            b = raw_law(pp)
            maxslope = max(maxslope, sum(abs(x-y) for x, y in zip(a, b)))
        slopes.append(maxslope)
    assert slopes == [F(1, 2)]*4+[F(1)]
    report['coordinate_TV_constants'] = list(map(str, slopes))
    roundcases = 0
    for m in range(1, 9):
        for k in range(81):
            p = F(k, 160)
            z = (2*m*p+F(1, 2)).numerator // (2*m*p+F(1, 2)).denominator
            q = F(z, 2*m)
            assert 0 <= z <= m and 0 <= q <= F(1, 2)
            assert abs(p-q) <= F(1, 4*m)
            roundcases += 1
    report['nearest_grid_cases'] = roundcases
    # Independently enumerate complete words, then aggregate by counts.
    wordcases = 0
    ps = raw_law(witness)
    for n in range(5):
        cs = counts(n)
        hist = {c: F(0) for c in cs}
        for word in product(range(4), repeat=n):
            c = tuple(word.count(i) for i in range(4))
            prob = F(1)
            for i in word:
                prob *= ps[i]
            hist[c] += prob
            wordcases += 1
        assert tuple(hist[c] for c in cs) == count_law(n, ps, cs)
    report['literal_word_to_multinomial_cases'] = wordcases
    fixtures = []
    for n, m in ((1, 1), (2, 1), (2, 2)):
        result = solve(n, m, F(1, 20))
        cs, ws, A, b, c = build_lp(n, m, F(1, 20))
        assert certify(A, b, c, list(map(F, result['primal'])), list(map(F, result['dual']))) == 1-F(result['grid_abstention'])
        if n == 1:
            assert F(result['grid_abstention']) == F(17, 20)
        fn = Path(__file__).with_name(f'certificate-n{n}-m{m}.json')
        fn.write_text(json.dumps(result, indent=2)+'\n')
        fixtures.append({k: result[k] for k in ['n', 'm', 'variables', 'constraints', 'pivots', 'grid_abstention', 'repaired_abstention']})
    report['exact_LP_certificates'] = fixtures
    report['status'] = 'passed; no Lean compilation or kernel replay performed'
    Path(__file__).with_name('verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
