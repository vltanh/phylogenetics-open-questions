"""Numerical cross-checks of the frontier K*(rho, t) of Theorem 6 (floating point; not a proof).

(a) against a multistart SLSQP optimizer of K over the constraint set (slsqp_frontier);
(b) against dense sampling of the constraint surface (h1 or h2 solved from M = rho K L);
(c) forward check: K(theta) <= K*(rho(theta), L(theta)) for random parameters, boundary-biased;
(d) sharpness: explicit parameters with M = rho K L, L > t and K within 1e-6 of K*.
"""
import sys
import numpy as np

sys.dont_write_bytecode = True
from common import kstar, L0f, Lcf, Lmf, LU0f


rng = np.random.default_rng(20261214)


def KML(g, x, h1, h2):
    c = g*(1 - g); u = g*g*h1; v = (1 - g)**2*h2
    return u + v + c*(3 - x), u + x*v + 2*c, g + (1 - g)*x


def slsqp_frontier(rho, p, starts=60, seed=0):
    """sup K over {M = rho K L, L >= p} by multistart SLSQP (an independent numerical method)."""
    from scipy.optimize import minimize
    rs = np.random.default_rng(seed)
    best = (-1, None)
    def kml(th):
        return KML(*th)
    cons = [{'type': 'eq', 'fun': lambda th: (lambda K, M, L: M - rho*K*L)(*kml(th))},
            {'type': 'ineq', 'fun': lambda th: kml(th)[2] - p}]
    bnds = [(1e-9, 1 - 1e-9), (1e-9, 1 - 1e-9), (0, 1), (0, 1)]
    for _ in range(starts):
        th0 = rs.uniform(0.02, 0.98, 4)
        r = minimize(lambda th: -kml(th)[0], th0, method='SLSQP', bounds=bnds, constraints=cons,
                     options=dict(ftol=1e-12, maxiter=500))
        if r.success:
            K, M, L = kml(r.x)
            if abs(M - rho*K*L) < 1e-8 and L >= p - 1e-9 and K > best[0]:
                best = (K, r.x)
    return best


def sample_sup(rho, t, n=400000):
    """max K over random points of {M = rho K L, L > t}, solving for h1 or for h2."""
    best = -1.0
    for solve_for in ('h1', 'h2'):
        g = rng.uniform(0, 1, n)
        x = np.where(rng.uniform(0, 1, n) < 0.5, rng.uniform(0, 1, n), rng.uniform(0, 1, n)**4)
        hfree = rng.uniform(0, 1, n)
        sel = rng.uniform(0, 1, n)
        hfree = np.where(sel < 0.25, 1.0, np.where(sel < 0.4, rng.uniform(0, 1e-3, n), hfree))
        L = g + (1 - g)*x; c = g*(1 - g); r = rho*L
        with np.errstate(divide='ignore', invalid='ignore'):
            if solve_for == 'h1':
                vv = (1 - g)**2*hfree
                uu = (r*(vv + c*(3 - x)) - x*vv - 2*c)/(1 - r)
                h = uu/g**2
            else:
                uu = g*g*hfree
                vv = (uu + 2*c - r*(uu + c*(3 - x)))/(r - x)
                h = vv/(1 - g)**2
            K = uu + vv + c*(3 - x)
        ok = (h > 0) & (h <= 1) & (L > t) & np.isfinite(K)
        if ok.any():
            best = max(best, K[ok].max())
    return best


def witness(rho, t, delta):
    """Explicit (g, x, h1, h2) near the optimal face; returns (K, L, residual, theta) or None."""
    if rho <= 1:
        T = max(t, L0f(rho))
        Ls = T + delta*(1 - T)
        # q(g) > 0 exactly for g > g_q (larger root of q); take g halfway between g_q and L
        A_ = 1 - rho*Ls; B_ = -(1 - Ls)*(1 - rho*Ls); C_ = -(1 - rho)*Ls
        gq = (-B_ + np.sqrt(max(B_*B_ - 4*A_*C_, 0.0)))/(2*A_)
        if not gq < Ls:
            return None
        g = 0.5*(gq + Ls)
    else:
        Ls = max(t, Lcf(rho) if rho < 2 else 0.0) + delta
        if Ls >= LU0f(rho):
            return None
        gUv = (2 - 3*rho*Ls + rho*Ls*Ls)/(1 - rho*Ls)
        g = min(Ls, gUv)*(1 - delta)
    x = (Ls - g)/(1 - g)
    c = g*(1 - g); r = rho*Ls
    # exit point: try v = (1-g)^2 first, else u = g^2
    vv = (1 - g)**2
    uu = (r*(vv + c*(3 - x)) - x*vv - 2*c)/(1 - r)
    if not (0 < uu <= g*g):
        uu = g*g
        vv = (uu + 2*c - r*(uu + c*(3 - x)))/(r - x)
        if not (0 < vv <= (1 - g)**2):
            return None
    h1, h2 = uu/g**2, vv/(1 - g)**2
    K, M, L = KML(g, x, h1, h2)
    return K, L, abs(M - rho*K*L), (g, x, h1, h2)


if __name__ == '__main__':
    print('(a) exact K* vs SLSQP (60 starts) and (b) dense sampling')
    rhos = [0.68, 0.7, 0.75, 0.8, 0.9, 0.95, 1.0, 1.05, 1.1, 1.2, 1.3, 1.5, 1.7, 1.9, 2.0, 2.5, 3.0, 5.0]
    ts = [0.01, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9]
    worst_above_slsqp = worst_above_sample = 0.0
    worst_gap_slsqp = worst_gap_sample = 0.0
    n_cmp = n_infeas_agree = n_infeas_disagree = 0
    rows = []
    for rho in rhos:
        for t in ts:
            ke = kstar(rho, t)
            Ks, th = slsqp_frontier(rho, t, starts=60, seed=1)
            ks = Ks if th is not None else None
            kd = sample_sup(rho, t, n=100000)
            kd = kd if kd > 0 else None
            if ke is None:
                if ks is None and kd is None:
                    n_infeas_agree += 1
                else:
                    n_infeas_disagree += 1
                    rows.append('  DISAGREE rho %.2f t %.2f exact empty, slsqp %s, sample %s' % (rho, t, ks, kd))
                continue
            n_cmp += 1
            if ks is not None:
                worst_above_slsqp = max(worst_above_slsqp, ks - ke)
                worst_gap_slsqp = max(worst_gap_slsqp, ke - ks)
            if kd is not None:
                worst_above_sample = max(worst_above_sample, kd - ke)
                worst_gap_sample = max(worst_gap_sample, ke - kd)
            rows.append('  rho %.2f t %.2f  exact %.6f  slsqp %s  sample %s' % (
                rho, t, ke, '%.6f' % ks if ks is not None else 'none', '%.6f' % kd if kd is not None else 'none'))
    print('\n'.join(rows))
    print('feasible grid points %d; infeasible agree %d, disagree %d' % (n_cmp, n_infeas_agree, n_infeas_disagree))
    print('max (SLSQP - exact) = %.2e   max (exact - SLSQP) = %.2e' % (worst_above_slsqp, worst_gap_slsqp))
    print('max (sample - exact) = %.2e  max (exact - sample) = %.2e' % (worst_above_sample, worst_gap_sample))

    print('\n(c) forward check on random parameters: K(theta) <= K*(rho(theta), L(theta))')
    N = 2000000
    g = rng.uniform(0, 1, N)
    x = np.where(rng.uniform(0, 1, N) < 0.5, rng.uniform(0, 1, N), rng.uniform(0, 1, N)**6)
    h1 = rng.uniform(0, 1, N); h2 = rng.uniform(0, 1, N)
    sel = rng.integers(0, 4, N)
    h1 = np.where(sel == 1, 1.0, np.where(sel == 2, rng.uniform(0, 1e-4, N), h1))
    sel = rng.integers(0, 4, N)
    h2 = np.where(sel == 1, 1.0, np.where(sel == 2, rng.uniform(0, 1e-4, N), h2))
    K, M, L = KML(g, x, h1, h2)
    rho = M/(K*L)
    worst = -np.inf; nfail = 0; nnone = 0
    for i in range(N):
        ks = kstar(rho[i], L[i]) if L[i] > 0 else None
        if ks is None:
            # L(theta) itself may equal the feasibility edge only in the limit; record
            nnone += 1
            continue
        d = K[i] - ks
        if d > worst:
            worst = d
        if d > 1e-9:
            nfail += 1
    print('N = %d draws; rho range [%.4f, %.4f]; draws with K* undefined at t = L(theta): %d' % (
        N, rho.min(), rho.max(), nnone))
    print('max K(theta) - K*(rho, L(theta)) = %.3e ; violations above 1e-9: %d' % (worst, nfail))

    print('\n(d) sharpness: explicit parameters with K within 1e-6 of K*')
    bad = 0; tested = 0; maxres = 0.0
    for k in range(3000):
        r = float(np.exp(rng.uniform(np.log(0.67), np.log(6))))
        tt = float(rng.uniform(0.001, 0.999))
        ke = kstar(r, tt)
        if ke is None:
            continue
        tested += 1
        ok = False
        for delta in [10.0**(-j) for j in range(3, 12)]:
            w = witness(r, tt, delta)
            if w is None:
                continue
            Kw, Lw, res, th = w
            inside = (0 < th[0] < 1 and 0 < th[1] < 1 and 0 < th[2] <= 1 and 0 < th[3] <= 1)
            if inside and Lw > tt and res < 1e-12 and Kw <= ke + 1e-12 and ke - Kw < 1e-6:
                ok = True; maxres = max(maxres, res)
                break
        if not ok:
            bad += 1
            print('  no witness at rho %.5f t %.5f K* %.6f' % (r, tt, ke))
    print('tested %d random (rho, t) with nonempty fibre; witnesses within 1e-6 found for %d; max |M - rho K L| = %.1e'
          % (tested, tested - bad, maxres))
