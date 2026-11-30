"""Independent exact finite checks; these do not replace the all-size proof."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from estimator import spectrum, recover_lags


def edge(i, r):
    return frozenset((i, i+r))


def cross_moment(L, r, s, rho):
    total = Fraction(0)
    for i, p, j, q in product(range(L), repeat=4):
        first = edge(i, r) ^ edge(p, s)
        second = edge(j, r) ^ edge(q, s)
        if first == second:
            total += rho**len(first)
    return total


def main():
    word_cases = balanced_cases = feature_entries = 0
    for m in range(2, 12):
        for k in range(2, m+1):
            balanced = 0
            for word in product((-1, 1), repeat=m):
                result = recover_lags(spectrum(word, k), m, k)
                expected_balanced = word[:k-1] == word[m-k+1:]
                assert (result is None) == expected_balanced
                if result is None:
                    balanced += 1
                else:
                    R, L, recovered = result
                    direct = [sum(word[i]*word[i+r] for i in range(L))
                              for r in range(1, R+1)]
                    assert direct == recovered, (m, k, word)
                    feature_entries += R
                word_cases += 1
            assert balanced == 2**(m-k+1), (m, k, balanced)
            balanced_cases += balanced
    moment_cases = classification_cases = 0
    for L in range(1, 7):
        for r in range(1, 6):
            for s in range(1, 6):
                for i, p, j, q in product(range(L), repeat=4):
                    matching = edge(i, r)^edge(p, s) == edge(j, r)^edge(q, s)
                    if r == s:
                        classified = (i == p and j == q) or (i == j and p == q) or (i == q and p == j)
                    else:
                        classified = ((i == j and p == q)
                            or (i == p and j == i+s and q == i+r)
                            or (p == i+r and j == i+s and q == i)
                            or (i == p+s and j == p and q == p+r)
                            or (i+r == p+s and j+s == i and q+r == p and j == q))
                    assert matching == classified, (L,r,s,i,p,j,q)
                    classification_cases += 1
                for rho in [Fraction(0),Fraction(1,5),Fraction(1,2),Fraction(4,5),Fraction(1)]:
                    cov = cross_moment(L,r,s,rho)-L*L*rho**4
                    if r == s:
                        exact = L*L*(1+rho**4)+4*max(0,L-r)*(rho**2-rho**4)-2*L*rho**4
                        assert cov == exact
                        assert 0 <= cov <= 3*L*L
                    else:
                        overlap = L+max(0,L-r)+max(0,L-s)+max(0,L-abs(r-s))
                        exact = overlap*(rho**2-rho**4)+4*max(0,L-max(r,s))*rho**2
                        assert cov == exact, (L,r,s,rho,cov,exact)
                        assert 0 <= cov <= 4*L
                    moment_cases += 1
    summary = dict(word_cases=word_cases,balanced_cases=balanced_cases,
                   recovered_feature_entries=feature_entries,
                   exact_covariance_cases=moment_cases,
                   exact_edge_classifications=classification_cases)
    print(json.dumps(summary, indent=2))
    Path(__file__).with_name('results.json').write_text(json.dumps(summary, indent=2)+'\n')


if __name__ == '__main__':
    main()
