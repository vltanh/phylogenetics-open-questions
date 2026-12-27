"""Cross-check of the exact placement test (triangle.py) against the exact solver of the catalogue
answer allman2024.1 (answers/packages/allman2024.1-stochastic-triangle-coordinates/checks/recover.py),
which decides the same images through another chart of the fibre. Usage:
    python crosscheck_allman2024_1.py PATH/TO/recover.py [N] [SEED]"""
import importlib.util
import random
import sys
from fractions import Fraction
import sympy as sp
sys.path.insert(0, __import__('os').path.dirname(__file__))
from triangle import forward, placements

spec = importlib.util.spec_from_file_location('recover', sys.argv[1])
rec = importlib.util.module_from_spec(spec); sys.modules['recover'] = rec; spec.loader.exec_module(rec)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 200
random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 0)

def theirs(d):
    sX, sY, sZ, mXY, mXZ, mYZ = d
    fib = rec.orientation_fibres((mXY, sX, sY, sZ, mXZ, mYZ))
    return sorted({'a': 'X', 'b': 'Y', 'c': 'Z'}[k] for k, f in fib.items() if f.pieces)

def rnd(lo=1, hi=99, den=100):
    return sp.Rational(random.randint(lo, hi), den)

agree = 0; counts = {}
for i in range(N):
    theta = (rnd(), rnd(), rnd(1, 100), rnd(1, 100), rnd(), rnd(), rnd())
    d = forward(theta)
    ours = placements(d); th = theirs(d)
    assert 'X' in ours, (theta, ours)
    if ours == th:
        agree += 1
    else:
        print('DISAGREE', theta, ours, th)
    counts[len(ours)] = counts.get(len(ours), 0) + 1
print(f'agree on {agree} of {N} random rational parameter points; placements per point: {counts}')
print('PASS' if agree == N else 'FAIL')
