"""Table of the switch points of K*(rho, t) and of the fixed point s*(rho) (floating point values of
the closed forms; the fixed point is the root in (L_-, L_U) of rho(rho+1)s^3 - 6 rho s^2 + 3(rho+1)s - 2)."""
import math
import numpy as np
from common import L0f, Lcf, Lmf, LU0f, c3f

print('rho     L0      kappa   | Lc      c3      L-      LU      s*      K*(rho,0+)')
for r in [0.70, 0.75, 0.80, 2*math.sqrt(2) - 2, 0.90, 1.0, 1.05, 1.1, 1.2, 1.3, 1.5, 1.75, 2.0, 2.5, 3.0, 5.0, 10.0]:
    if r <= 1:
        print('%.4f  %.4f  %.4f  |' % (r, L0f(r), (3*r - 2)/r**2))
        continue
    Lm, LU = Lmf(r), LU0f(r)
    roots = np.roots([r*(r + 1), -6*r, 3*(r + 1), -2])
    ss = [z.real for z in roots if abs(z.imag) < 1e-12 and Lm < z.real < LU]
    Lc = Lcf(r)
    print('%.4f  %.4f  %.4f  | %7.4f %.4f  %.4f  %.4f  %s  %.4f' % (
        r, L0f(r), (3*r - 2)/r**2, Lc, c3f(r), Lm, LU, ' '.join('%.4f' % z for z in ss),
        c3f(r) if r < 2 else 2/r))
