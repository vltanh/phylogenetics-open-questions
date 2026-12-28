"""Sample image or ratio boundaries by bisection. Pass image or ratio, draw count and seed."""
import sys
import numpy as np
import mpmath as mp
import sympy as sp
sys.path.insert(0, __import__('os').path.dirname(__file__))
import fast
from fast import in_image, in_R, forward, to_ratios
fast.PRECISE = True
from surfaces_lib import candidates, al, be, ta, sX, sY, sZ

mode = sys.argv[1] if len(sys.argv) > 1 else 'image'
N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
cand = candidates()
if mode == 'ratio':
    cand = {k: v for k, v in cand.items() if k.startswith(('S00', 'S01', 'S10')) and sp.total_degree(v) > 1}
    cand['alpha=1'] = al - 1; cand['beta=1'] = be - 1
    dim, member = 3, lambda q: in_R(*q)
else:
    dim, member = 6, lambda q: in_image(*q)
vars6 = (al, be, ta, sX, sY, sZ)
fs = {k: sp.lambdify(vars6, v, 'mpmath') for k, v in cand.items()}
gs = {k: [sp.lambdify(vars6, sp.diff(v, w), 'mpmath') for w in vars6] for k, v in cand.items()}


def residual(k, pt):
    """Scale the polynomial residual by its gradient norm at the proposed boundary.

    Evaluate both at high precision to limit cancellation near the product triple.
    """
    pt6 = tuple(map(mp.mpf, pt)) + (mp.mpf('0.5'),)*(6 - len(pt))
    val = abs(fs[k](*pt6))
    g = mp.sqrt(mp.fsum(f(*pt6)**2 for f in gs[k]))
    return float(val/g if g else val)


found = 0; counts = {}; unexplained = []
while found < N:
    th = (rng.uniform(.02, .98), rng.uniform(.02, .98), rng.uniform(.02, 1), rng.uniform(.02, 1),
          *rng.uniform(.05, .98, 3))
    p0 = np.array(to_ratios(forward(th))[:dim])
    if not member(p0):
        continue
    k = rng.integers(0, dim); step = np.zeros(dim); step[k] = rng.choice([-1, 1])
    sc = 0.02*max(abs(p0[k]), 0.05); lo, hi = 0.0, None
    for j in range(1, 300):
        if not member(p0 + j*sc*step):
            hi = j*sc; break
        lo = j*sc
    if hi is None:
        continue
    for _ in range(45):
        mid = (lo + hi)/2
        (lo, hi) = (mid, hi) if member(p0 + mid*step) else (lo, mid)
    bp = p0 + (lo + hi)/2*step
    if not (1e-4 < bp[2] < 1 - 1e-4) or (dim == 6 and (min(bp[3:]) < 1e-9 or bp[5] > 1 - 1e-9)):
        continue   # the edge of the coordinate domain
    found += 1
    hit = [kk for kk in cand if residual(kk, bp) < 1e-8]
    for kk in hit:
        counts[kk] = counts.get(kk, 0) + 1
    if not hit:
        unexplained.append(bp)
print(f'mode {mode}: {found} boundary estimates, minimum normalized residual >= 1e-8 for {len(unexplained)}')
print('kinds hit:', dict(sorted(counts.items())))
for bp in unexplained:
    near = sorted((residual(kk, bp), kk) for kk in cand)[:2]
    print('  ', np.round(bp, 6), 'nearest', [(f'{d:.1e}', kk) for d, kk in near])
