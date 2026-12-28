"""Monte Carlo cross-checks of the identifiability theorems (floating point; not a proof).

(a) 1,500 draws (seed 4, parameters of the hybrid above A uniform), classified with the exact
    images, and compared draw by draw with an optimizer-based test of Im(B) (SLSQP, 25 starts);
(b) for every draw put in Im(B) or Im(S) by the exact test, explicit parameters of that placement
    reproducing the data (constructive membership);
(c) large samples: identifiable fractions for the hybrid above A and above S;
(d) agreement of the frontier form (Theorem 6) and the polynomial form (Theorem 7) of Im(A).
"""
import sys
import math
import numpy as np
from common import (kstar, in_imS, in_imA, in_imA_poly, theta_data_A, L0f, Lcf, LU0f)

sys.dont_write_bytecode = True


def in_imB(m, a, b):
    return in_imA(m, b, a)


def construct_A(m, a, b):
    """Parameters (g, x, h1, h2, p_A, p_B) of a hybrid above A giving data (m, a, b), or None."""
    rho = m/(a*b)
    for j in range(2, 14):
        d = 10.0**(-j)
        if rho <= 1:
            Ls = max(b, L0f(rho))
            Lt = Ls + d*(1 - Ls)
            # g in (g_q, L): g_q = larger root of q
            A_ = 1 - rho*Lt; B_ = -(1 - Lt)*(1 - rho*Lt); C_ = -(1 - rho)*Lt
            disc = B_*B_ - 4*A_*C_
            gq = (-B_ + math.sqrt(max(disc, 0)))/(2*A_)
            if not gq < Lt:
                continue
            gg = 0.5*(gq + Lt)
        else:
            Ls = max(b, Lcf(rho) if rho < 2 else 0.0)
            Lt = Ls + d*(LU0f(rho) - Ls)
            gUv = (2 - 3*rho*Lt + rho*Lt*Lt)/(1 - rho*Lt)
            gg = min(Lt, gUv)*(1 - d)
        xx = (Lt - gg)/(1 - gg)
        c = gg*(1 - gg); r = rho*Lt
        vv = (1 - gg)**2
        uu = (r*(vv + c*(3 - xx)) - xx*vv - 2*c)/(1 - r)
        if not (0 < uu <= gg*gg):
            uu = gg*gg
            vv = (uu + 2*c - r*(uu + c*(3 - xx)))/(r - xx)
            if not (0 < vv <= (1 - gg)**2):
                continue
        K = uu + vv + c*(3 - xx)
        if K > a and Lt > b:
            th = (gg, xx, uu/gg**2, vv/(1 - gg)**2, a/K, b/Lt)
            if all(0 < z < 1 for z in (th[0], th[1], th[4], th[5])) and 0 < th[2] <= 1 and 0 < th[3] <= 1:
                return th
    return None


def construct_S(m, a, b):
    """Parameters (g, x, p_A, p_B) of a hybrid above S (A at the gamma node) giving (m, a, b)."""
    rho = m/(a*b)
    # P in (a, 1) with Q(P) = (1-P)/(1-rho P) > b, i.e. P < P_max = (1 - b)/(1 - rho b)
    Pmax = (1 - b)/(1 - rho*b)
    if not Pmax > a:
        return None
    P = 0.5*(a + min(Pmax, 1.0))
    Q = (1 - P)/(1 - rho*P)
    xx = P + Q - 1
    gg = (1 - Q)/(2 - P - Q)
    th = (gg, xx, a/P, b/Q)
    return th if all(0 < z < 1 for z in th) else None


def data_S(gg, xx, la, lb):
    LY = gg + (1 - gg)*xx; LZ = 1 - gg + gg*xx
    return la*lb*xx, la*LY, lb*LZ


if __name__ == '__main__':
    from xcheck_frontier import slsqp_frontier as frontier  # an independent optimizer
    print('(a) 1,500 draws (seed 4)')
    rng = np.random.default_rng(4)
    N = 1500
    draws = []
    for i in range(N):
        g, x, h1, h2, lA, lB = rng.uniform(0, 1, 6)
        draws.append((g, x, h1, h2, lA, lB))
    cnt = dict(B=0, S=0, ident=0, rho_gt_1=0, sA_ge_1=0)
    exact_B = []
    for (g, x, h1, h2, lA, lB) in draws:
        m, a, b = theta_data_A(g, x, h1, h2, lA, lB)
        inb = in_imB(m, a, b); ins = in_imS(m, a, b)
        exact_B.append(inb)
        cnt['B'] += inb; cnt['S'] += ins; cnt['ident'] += (not inb and not ins)
        cnt['rho_gt_1'] += (m > a*b); cnt['sA_ge_1'] += (a >= 1)
    print('exact images:', cnt)

    # draw-by-draw comparison with the optimizer test (25 starts)
    dis = []
    for i, (g, x, h1, h2, lA, lB) in enumerate(draws):
        m, a, b = theta_data_A(g, x, h1, h2, lA, lB)
        Kb, th = frontier(m/(a*b), a, starts=25)
        num_B = th is not None and b < Kb
        if num_B != exact_B[i]:
            dis.append((i, m/(a*b), a, b, Kb, kstar(m/(a*b), a)))
    print('draws where the optimizer test and the exact test of Im(B) differ: %d' % len(dis))
    for z in dis[:20]:
        print('  draw %d rho %.5f s_A %.5f s_B %.5f  optimizer K* %.6f  exact K* %s' % z)

    print('\n(b) constructive membership for every draw the exact test puts in Im(B) or Im(S)')
    nB = nS = okB = okS = 0; errB = errS = 0.0
    for (g, x, h1, h2, lA, lB) in draws:
        m, a, b = theta_data_A(g, x, h1, h2, lA, lB)
        if in_imB(m, a, b):
            nB += 1
            th = construct_A(m, b, a)          # hybrid above B: roles of A and B exchanged
            if th is not None:
                mm, bb, aa = theta_data_A(*th)
                e = max(abs(mm - m), abs(aa - a), abs(bb - b)); errB = max(errB, e)
                okB += e < 1e-10
        if in_imS(m, a, b):
            nS += 1
            th = construct_S(m, a, b)
            if th is not None:
                mm, aa, bb = data_S(*th)
                e = max(abs(mm - m), abs(aa - a), abs(bb - b)); errS = max(errS, e)
                okS += e < 1e-10
    print('Im(B): %d draws, reproduced by explicit parameters: %d (max error %.1e)' % (nB, okB, errB))
    print('Im(S): %d draws, reproduced by explicit parameters: %d (max error %.1e)' % (nS, okS, errS))

    print('\n(c) large samples, exact tests')
    rng = np.random.default_rng(2026)
    N = 1000000
    g, x, h1, h2, lA, lB = rng.uniform(0, 1, (6, N))
    m, a, b = theta_data_A(g, x, h1, h2, lA, lB)
    rho = m/(a*b)
    # closed form of Theorem 9: rho > 1 and (s_A >= 1 or P_V' >= 0)
    PVp = (b - m)**2 - (1 - a)*(2*b - (3 - a)*m)
    closed = (rho > 1) & ((a >= 1) | (PVp >= 0))
    identA = 0; disA = 0
    for i in range(N):
        img = (not in_imS(m[i], a[i], b[i])) and (not in_imB(m[i], a[i], b[i]))
        identA += img
        disA += (img != bool(closed[i]))
    print('hybrid above A, N = %d: rho > 1 in %.4f; identifiable (exact images) %d = %.4f; '
          'closed form of Theorem 9 %d; draws where they differ %d; s_A >= 1 in %.4f'
          % (N, (rho > 1).mean(), identA, identA/N, closed.sum(), disA, (a >= 1).mean()))
    g, x, lA, lB = rng.uniform(0, 1, (4, N))
    mS, aS, bS = data_S(g, x, lA, lB)
    PI = mS**2 - 3*mS*bS + 2*aS*bS**2; PIp = mS**2 - 3*mS*aS + 2*bS*aS**2
    closedS = (PI >= 0) & (PIp >= 0)
    rhoS = mS/(aS*bS)
    identS = 0; disS = 0
    for i in range(N):
        img = (not in_imA(mS[i], aS[i], bS[i])) and (not in_imB(mS[i], aS[i], bS[i]))
        identS += img
        disS += (img != bool(closedS[i]))
    print('hybrid above S, N = %d: identifiable (exact images) %d = %.4f; closed form of Theorem 8 %d; '
          'draws where they differ %d; rho >= 2 sqrt2 - 2 and identifiable: %d; rho <= 2/3: %.4f'
          % (N, identS, identS/N, closedS.sum(), disS, (closedS & (rhoS >= 2*math.sqrt(2) - 2)).sum(),
             (rhoS <= 2/3).mean()))

    print('\n(d) Theorem 6 (frontier) vs Theorem 7 (polynomial inequalities) on random data')
    rng = np.random.default_rng(7)
    n = 1000000
    dis = 0; inn = 0
    for i in range(n):
        a_, b_ = rng.uniform(0, 1.3, 2)
        m_ = a_*b_*rng.uniform(0.5, 4.0)
        u1 = in_imA(m_, a_, b_); u2 = in_imA_poly(m_, a_, b_)
        inn += u1
        if u1 != u2:
            dis += 1
    print('%d random points, %d in Im(A), disagreements %d' % (n, inn, dis))
