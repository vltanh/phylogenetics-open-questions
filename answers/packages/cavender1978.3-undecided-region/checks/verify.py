#!/usr/bin/env python3
"""Independent finite arithmetic checks; the infinite theorems are in Lean/source."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from design import regret, raw_law, law, counts, count_law, solve, build_lp, certify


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
    for m in (1, 2, 3, 5, 8, 16, 32):
        for i in range(101):
            p = F(i, 200)
            for r in (F(0), F(1), p, F(1, 2), F(3, 5), F(1, 99)):
                j = next(j for j in range(1, m+1) if
                         2*m*m*min(F(1, 2), (p+r)/2) <= j*(j+1))
                q = F(j*j, 2*m*m)
                assert r*p/q + (1-r)*(1-p)/(1-q) <= 1 + F(1, m*m)
    squared = []
    for n, m, alpha in ((0, 1, F(1,20)), (1, 2, F(1, 1000)), (2, 2, F(1,20))):
        result = solve(n, m, alpha, squared=True)
        cs, ws, A, b, c = build_lp(n, m, alpha, squared=True)
        x, y = [list(map(F, result[k])) for k in ('primal', 'dual')]
        assert certify(A, b, c, x, y) == 1-F(result['grid_abstention'])
        scale = F(result['scale'])
        assert 1-scale == F(result['proved_gap_bound']) <= F(5*n, 1+m*m)
        assert F(result['repaired_abstention']) == 1-scale*(1-F(result['grid_abstention']))
        # Test literal off-grid laws, including a boundary and the worst two-site example.
        for p in [witness] + list(product((F(0), F(1, 6), F(2, 5)), repeat=5)):
            ps = raw_law(p)
            for true in range(3):
                law_i = list(ps)
                law_i[1], law_i[1+true] = law_i[1+true], law_i[1]
                risk = F(0)
                for word in product(range(4), repeat=n):
                    row = cs.index(tuple(word.count(z) for z in range(4)))
                    mass = F(1)
                    for z in word:
                        mass *= law_i[z]
                    risk += mass*sum(x[3*row+j] for j in range(3) if j != true)
                assert scale*risk <= alpha
        squared.append({k: result[k] for k in ('n','m','alpha','scale','repaired_abstention')})
    report['squared_grid'] = squared
    # Cross-check the minimax formula by optimizing the literal corner constraints.
    exact = []
    assert set(raw_law(p) for p in corners) == {
        (F(1), 0, 0, 0), (F(1,2), F(1,2), 0, 0),
        (F(3,4), F(1,4), 0, 0), (F(3,4), 0, F(1,4), 0),
        (F(3,4), 0, 0, F(1,4)), (F(5,8), F(1,8), F(1,8), F(1,8))}
    for alpha in (F(1,20), F(1,5), F(1,4), F(1,3), F(3,8), F(2,3), F(4,5)):
        cert = regret(1, 1, alpha)
        c = min(F(1), 3*alpha/2)
        H = min(F(1), 5*alpha/2, (5*alpha+1)/4, alpha+F(1,3))
        R = 3*(H-c)/4
        assert F(cert['grid_regret']) == F(cert['lower']) == F(cert['upper']) == R
        assert max(F(z['commitment']) for z in cert['oracles']) == H
        if alpha <= F(2,3):
            b, u = c-R, c+5*R/3
            d, z = alpha-2*R/3, alpha+2*R
            rule = [[b/3]*3]+[[u-(d if i == j else z) for i in range(3)]
                              for j in range(3)]
            assert all(isinstance(x, F) for row in rule for x in row)
            assert all(min(row) >= 0 and sum(row) <= 1 for row in rule)
            for p in corners:
                for i in range(3):
                    ps = list(raw_law(p))
                    ps[1], ps[1+i] = ps[1+i], ps[1]
                    commitment = sum(s*sum(row) for s, row in zip(ps, rule))
                    assert commitment-sum(s*row[i] for s, row in zip(ps, rule)) <= alpha, (alpha,ps,rule,i,commitment)
                    assert (H if ps[0] == F(1,2) else c)-commitment <= R
        exact.append({'alpha': str(alpha), 'regret': str(R)})
    report['one_site_regret'] = exact
    for n, m in ((0, 1), (2, 1), (2, 2)):
        cert = regret(n, m, F(1,20))
        assert 0 <= F(cert['lower']) <= F(cert['upper']) <= 1
        assert F(cert['upper']) - F(cert['lower']) <= 3*(1-F(cert['scale']))
    report['status'] = 'exact arithmetic passed'
    Path(__file__).with_name('verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
