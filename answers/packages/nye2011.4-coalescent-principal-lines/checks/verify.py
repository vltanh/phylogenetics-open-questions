"""Independent exact finite-statistic and coalescent-moment checks."""
from fractions import Fraction as F
from itertools import product
from math import exp, factorial, isclose
import random
from model import PAIRS, TC, empirical, moments, fit, fit_law, symmetry_law, adaptive_symmetry_law, critical_null_law, msc_moments, limit_parameters, critical_values


def direct_scores(data, objective):
    n = len(data)
    counts = [sum(j == k for j, _ in data) for k in range(3)]
    major = next((k for k in range(3) if 2*counts[k] > n), None)
    a = F(0) if major is None else sum(r for j, r in data if j == major)/counts[major]
    scores = {}
    for j, k in PAIRS:
        if major is not None and major not in (j, k):
            continue
        z = [r if ray == j else -r if ray == k else F(0) for ray, r in data]
        anchor = a if major == j else -a if major == k else F(0)
        if objective == "parallel":
            value = sum((x-anchor)**2 for x in z)/n
        elif objective == "centered":
            mean = sum(z)/n
            value = sum((x-mean)**2 for x in z)/n
        else:
            # The metric projection is the observation on the two included rays,
            # and the origin on the omitted ray.
            value = sum(r*r for ray, r in data if ray not in (j, k))/n
        scores[(j, k)] = value
    return scores


def selection_probabilities(law, n, objective):
    probs = {pair:F(0) for pair in PAIRS}
    for draw in product(range(len(law)), repeat=n):
        data = [(law[i][0], law[i][1]) for i in draw]
        weight = F(1)
        for i in draw:
            weight *= law[i][2]
        best = fit(data, objective)["pairs"]
        for pair in best:
            probs[pair] += weight/len(best)
    assert sum(probs.values()) == 1
    return probs


def simpson(f, a, b, n=4000):
    if a == b:
        return 0.0
    h = (b-a)/n
    return h*(f(a)+f(b)+4*sum(f(a+i*h) for i in range(1,n,2))+
              2*sum(f(a+i*h) for i in range(2,n,2)))/3


def check_intervals():
    from model import local_star, score_intervals
    from math import log, sqrt
    for n in [1, 5, 17, 82]:
        for i in range(n+1):
            for j in range(n+1-i):
                counts = [i, j, n-i-j]
                sample = [k for k in range(3) for _ in range(counts[k])]
                result = score_intervals(sample)
                eps = result['epsilon']
                assert isclose(float(eps),sqrt(log(80)/(2*n)),rel_tol=1e-14)
                for a in range(3):
                    for u in (F(1), F(3,4), F(1,4), F(1,25)):
                        p = [u/3]*3
                        p[a] = 1-2*u/3
                        if any(F(c,n) >= v+eps for c,v in zip(counts,p)):
                            continue
                        if F(counts[a],n) <= p[a]-eps:
                            continue
                        for key, value in [('p', p[a]), ('W', 2-2*u/3), ('r', 2*u/3)]:
                            l, h = result[key]
                            assert l <= value <= h
                        assert a in result["candidate_rays"]
                        assert all(pair in result['lines'] for pair in PAIRS if a in pair or u == 1)
    assert score_intervals([2]*300)["lines"] == ((0,2),(1,2))
    assert score_intervals([2]*300,triples=8)["epsilon"] > score_intervals([2]*300)["epsilon"]
    for labels, a, m in [([], F(1,3), 1), ([3], F(1,3), 1), ([0], 1, 1), ([2], 0, 1), ([2], F(1,3), 0)]:
        try:
            score_intervals(labels,a,m)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid interval input")
    for z in product(range(-2,3), repeat=3):
        for h in [0, F(1,3), 2]:
            r, v = local_star(h,z)
            w = [z[0]+2*h, z[1], z[2]]
            assert v == max(w[j]+w[k] for j,k in PAIRS)-2*h
            assert r == min(w)
            assert (r > min(z)) == (h > 0 and z[0] < min(z[1:]))
    for t,d,x in product((0, TC, 1, 3), (0,0.01,0.25), (0,0.05,TC,1,5)):
        def density(t):
            return exp(-abs(x-t))/2-exp(-x-t)/6
        ratio = density(t+d)/density(t)
        assert exp(-d)-1e-13 <= ratio <= exp(2*d)+1e-13



def main():
    check_intervals()
    assert limit_parameters(1000000)["native_smooth_variance"] == 20
    for bad in [lambda: symmetry_law([(1,1)],3),
                lambda: critical_null_law([(0,1),(3,2)]),
                lambda: critical_null_law([(0,1),(1,0)])]:
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("Invalid resampling input")
    rng = random.Random(201104)
    comparisons = 0
    for _ in range(240):
        data = [(rng.randrange(3), F(rng.randrange(1,18),rng.randrange(1,8))) for _ in range(rng.randrange(1,13))]
        for objective in ("parallel","centered","residual"):
            assert fit(data,objective)["scores"] == direct_scores(data,objective)
            comparisons += 1
        for con in (None,0,1,2):
            law = symmetry_law(data,con)
            rows = moments(law)
            if con is None:
                assert rows[0] == rows[1] == rows[2]
            else:
                a,b = [k for k in range(3) if k != con]
                assert rows[a] == rows[b]
    bootstrap = 0
    fixtures = [[(0,F(1)),(0,F(2)),(1,F(1))],
                [(0,F(1)),(1,F(1)),(2,F(2))],
                [(0,F(1,2)),(1,F(2)),(2,F(3))]]
    for data in fixtures:
        for objective in ("parallel","centered","residual"):
            p = selection_probabilities(symmetry_law(data,0),3,objective)
            assert p[(0,1)] == p[(0,2)]
            p = selection_probabilities(symmetry_law(data,None),3,objective)
            assert p[(0,1)] == p[(0,2)] == p[(1,2)] == F(1,3)
            bootstrap += 2
        rows = moments(critical_null_law(data,0))
        assert [row[0] for row in rows] == [F(1,2),F(1,4),F(1,4)]
    # Independent density integration, split at the nonsmooth point T.
    integrals = 0
    for T in (0.0,0.05,TC,0.6,2.0):
        u = exp(-T)
        con,dis = msc_moments(T)
        for k in range(5):
            f = lambda x: x**k*(-u*exp(-x)/6+exp(-abs(x-T))/2)
            value = simpson(f,0,T)+simpson(f,T,T+45)
            assert isclose(value,con[k],rel_tol=2e-8,abs_tol=2e-8),(T,k,value,con[k])
            assert isclose(dis[k],u*factorial(k)/3,rel_tol=1e-14)
            integrals += 1
    for T in (0.001,0.1,0.2,0.4,1.0,3.0,10.0):
        q = limit_parameters(T)
        assert all(v>0 for k,v in q.items() if "variance" in k),q
    crit = critical_values()
    assert isclose(crit["V1"]-crit["V0"],TC+0.25)
    assert adaptive_symmetry_law([(0,F(1)),(1,F(1)),(2,F(1))])[1] == "all_three"
    assert adaptive_symmetry_law([(0,F(9)),(1,F(1)),(2,F(1))])[1] == "discordant_pair"
    # Exact centering required by the two bootstrap schemes.
    for data in fixtures:
        q = symmetry_law(data,0)
        r = moments(q)
        assert r[1] == r[2]
        if r[0][2] >= r[1][2]:
            expected = r[0][2]+r[1][2]-(r[0][1]-r[1][1])**2
            # The expected expression is valid if those pairs win the centered criterion.
            if expected >= 2*r[1][2]:
                assert fit_law(q,"centered")["value"] == expected
    for radius in (F(0),F(-1)):
        try:
            fit([(0,radius)])
        except ValueError:
            pass
        else:
            raise AssertionError("unresolved/negative input was accepted")
    print(f"Checked {comparisons} scores, {bootstrap} bootstrap laws and {integrals} integrals.")
    print(crit)


if __name__ == "__main__":
    main()
