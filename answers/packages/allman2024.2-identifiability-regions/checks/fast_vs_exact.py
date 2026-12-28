"""Compare floating-point and exact tests on rational inputs."""
import random
import sys
import sympy as sp
sys.path.insert(0, __import__('os').path.dirname(__file__))
import fast
import triangle
N = int(sys.argv[1]) if len(sys.argv) > 1 else 100
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
bad = 0
for _ in range(N):
    th = tuple(sp.Rational(random.randint(1, 99), 100) for _ in range(7))
    ex = triangle.placements(triangle.forward(th))
    fl = fast.placements(fast.forward(tuple(float(v) for v in th)))
    if ex != fl:
        bad += 1; print('DIFFER', th, ex, fl)
print(f'{N - bad} of {N} agree:', 'PASS' if bad == 0 else 'FAIL')

sys.exit(1 if bad else 0)
