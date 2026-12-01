"""Independent exact sample checks for the parameter-free signed-count test."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

from root_test import law, choose_left_sign_probability, sign_risk, exact_risk
from verify import dec


def run():
    triples = full_samples = ternary_samples = 0
    for X, Y, r in product((F(1, 100), F(1, 2), F(1)), repeat=3):
        p, q = law(X, Y, r)
        a, b = p[5] + p[8], p[4] + p[11]
        c = 1 - a - b
        assert 0 < b < a and c >= F(1, 3)
        assert (q[5] + q[8], q[4] + q[11]) == (b, a)
        beta = 2 * dec(a * b).sqrt() + dec(c)
        gap = (dec(p[5]).sqrt() - dec(p[4]).sqrt())**2
        eps = X * Y**5 * r**2
        assert abs(beta - (1 - 2 * gap)) < Decimal('1e-65')
        assert beta <= 1 - dec(eps / 108)
        for m in range(4):
            risk = F(0)
            for sample in product(range(3), repeat=m):
                pp = qq = F(1)
                score = 0
                for i in sample:
                    pp *= (a, b, c)[i]
                    qq *= (b, a, c)[i]
                    score += (1, -1, 0)[i]
                assert (pp > qq) == (score > 0)
                assert (pp < qq) == (score < 0)
                risk += min(pp, qq) / 2
                ternary_samples += 1
            assert risk == sign_risk(X, Y, r, m)
            assert dec(risk) <= (1 - dec(eps / 108))**m / 2 + Decimal('1e-65')
        triples += 1

    X, Y, r = F(1, 2), F(1, 3), F(63, 64)
    p, q = law(X, Y, r)
    for m in range(4):
        left = right = F(0)
        for sample in product(range(1, 16), repeat=m):
            pp = qq = F(1)
            for i in sample:
                pp *= p[i - 1]
                qq *= q[i - 1]
            choose_left = choose_left_sign_probability(sample)
            left += pp * (1 - choose_left)
            right += qq * choose_left
            full_samples += 1
        assert left == right == sign_risk(X, Y, r, m)
        assert exact_risk(X, Y, r, m) <= left
    result = {
        'rational_parameter_triples': triples,
        'complete_ternary_samples_checked': ternary_samples,
        'complete_full_quintet_samples_checked': full_samples,
        'decision_depends_on_branch_parameters': False,
        'Lean': 'source reviewed; compilation and kernel checks not run',
    }
    Path(__file__).with_name('sign_results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 80
        run()
