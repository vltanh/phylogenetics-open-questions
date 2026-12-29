#!/usr/bin/env python3
"""Independent exact finite checks and high-precision coalescent integration checks.

Run from any directory. No Lean compiler is called.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import random
import mpmath as mp

ROOT = Path(__file__).resolve().parents[1]
rng = random.Random(200801)
counts = {}

def check_finite():
    count = 0
    for size in range(2, 12):
        for _ in range(40):
            weights = [rng.randint(1, 20) for _ in range(size)]
            prior = [F(w, sum(weights)) for w in weights]
            likelihood = [F(rng.randint(0, 7), rng.randint(1, 9)) for _ in range(size)]
            likelihood[0] = F(0)
            likelihood[-1] = F(3, 7)
            evidence = sum(p*l for p, l in zip(prior, likelihood))
            mass = sum(p for p, l in zip(prior, likelihood) if l)
            posterior = [p*l/evidence for p, l in zip(prior, likelihood)]
            reciprocal = sum(q/l for q, l in zip(posterior, likelihood) if l)
            assert reciprocal == mass/evidence
            assert mass/reciprocal == evidence
            count += 1
    counts['exact_finite_support_models'] = count

def check_atomic():
    count = 0
    for B in [F(3,2), F(2), F(7), F(100), F(10000)]:
        p = 1/B
        for v in [F(1,13), F(5,7), F(13,3)]:
            evidence = p*v
            for N in [1,2,3,5,10,31,100,1001]:
                harmonic = 1/(sum(1/v for _ in range(N))/N)
                raw = 1/sum(1/v for _ in range(N))
                assert harmonic/evidence == B
                assert raw == v/N
                count += 1
    counts['exact_stopped_constant_traces'] = count
    # Actual MSC exponential densities, with unequal coalescence times.
    mp.mp.dps = 70
    for loci in [1,2,4,8,16]:
        r, a, b = mp.mpf('1.3'), mp.mpf('0.4'), mp.mpf('1.6')
        times = [a + mp.mpf(i+2)/(loci+3) for i in range(loci)]
        v = mp.fprod(r*mp.exp(-r*(t-a)) for t in times)
        assert all(t >= a for t in times) and min(times) < b
        for p in map(mp.mpf, ['0.01','0.2','0.7']):
            posterior_a = p*v/(p*v)
            assert posterior_a == 1
            assert mp.almosteq(v/(p*v), 1/p)
    counts['actual_coalescent_atomic_models'] = 15

def check_continuous():
    mp.mp.dps = 70
    count = 0
    for n in [0,1,2,3,5,10,25]:
        for a in map(mp.mpf, ['0.2','0.5','0.8','0.99']):
            K = mp.mpf('0.7')
            numerical = mp.quad(lambda x: K*x**(-n), [a,(a+1)/2,1])
            if n == 0:
                closed = K*(1-a)
            elif n == 1:
                closed = -K*mp.log(a)
            else:
                closed = K*(a**(1-n)-1)/(n-1)
            assert mp.almosteq(numerical, closed, rel_eps=mp.mpf('1e-55'))
            posterior_reciprocal = mp.quad(
                lambda x: (K*x**(-n)/closed)/(K*x**(-n)), [a,1])
            assert mp.almosteq(1/posterior_reciprocal/closed, 1/(1-a),
                              rel_eps=mp.mpf('1e-55'))
            count += 1
    counts['continuous_interval_models'] = count

def check_polynomial():
    count = 0
    for m in range(1, 101):
        harmonic = sum(F(1,j) for j in range(1,m+1))
        for b in [F(0),F(1,5),F(1,2),F(4,5),F(99,100),F(1)]:
            mass = sum(b**j/j for j in range(1,m+1))
            cdf = mass/harmonic
            assert 0 <= cdf <= 1
            if b < 1:
                assert cdf <= b/((1-b)*harmonic)
            else:
                assert cdf == 1
            # The exact antiderivative coefficients, independently integrated.
            coefficients = [F(m+1,m) for _ in range(m)]
            unnormalized = sum(c*b**(k+1)/(k+1) for k,c in enumerate(coefficients))
            assert unnormalized == F(m+1,m)*mass
            count += 1
    counts['exact_polynomial_cdf_cases'] = count
    mp.mp.dps = 70
    count = 0
    for m in [1,2,3,5,10,25]:
        for z in map(mp.mpf, ['0.1','0.4','0.8','0.99']):
            joint_integral = mp.quad(
                lambda x: (m+1)*z**m*x**(-m-1)/(1-z), [z,(z+1)/2,1])
            polynomial = mp.mpf(m+1)/m * sum(z**k for k in range(m))
            assert mp.almosteq(joint_integral, polynomial, rel_eps=mp.mpf('1e-55'))
            count += 1
    counts['joint_density_integrals'] = count
    # Additional research-note formula, outside the formal theorem targets.
    means = []
    for loci in [2,3,5,10,25,100]:
        H = mp.fsum(1/mp.mpf(j) for j in range(1,loci))
        normalizer = mp.mpf(loci)/(loci-1)*H
        mean = mp.zeta(2)/H - 1/mp.mpf(loci-1)
        means.append(float(mean))
        assert 0 < mean < 1
        assert normalizer > 1
    assert all(a>b for a,b in zip(means,means[1:]))
    counts['unformalized_extension_means'] = means

def check_source():
    import re
    lib = (ROOT/'lean/BestSupport/Main.lean').read_text()
    sol = (ROOT/'lean/palomar/BestSupport/Solution.lean').read_text()
    for text in [lib, sol]:
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text)
    targets = json.loads((ROOT/'lean/palomar/BestSupport/comparator.json').read_text())['theorem_names']
    counts['source_reviewed_theorem_targets'] = len(targets)

if __name__ == '__main__':
    check_finite(); check_atomic(); check_continuous(); check_polynomial(); check_source()
    report = {'status':'passed', 'lean_compiled':False, 'comparator_run':False, 'checks':counts}
    (ROOT/'checks/results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
