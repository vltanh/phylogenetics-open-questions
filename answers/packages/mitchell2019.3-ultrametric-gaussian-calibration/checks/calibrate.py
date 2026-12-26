#!/usr/bin/env python3
"""Gaussian three-point calibration.

The default p-value interval uses Fraction arithmetic, alternating-series bounds,
and integer square roots.  It is certified for the mathematical normal model
and exact rational inputs.  Optional adaptive calculations use floating-point
SciPy special functions: their displayed error bound controls discretization,
not floating-point special-function errors.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
import json


def fraction(x):
    return x if isinstance(x, F) else F(str(x))


def det3(s):
    return (s[0][0]*(s[1][1]*s[2][2]-s[1][2]*s[2][1])
            -s[0][1]*(s[1][0]*s[2][2]-s[1][2]*s[2][0])
            +s[0][2]*(s[1][0]*s[2][1]-s[1][1]*s[2][0]))


def validate_covariance(cov):
    s = [[fraction(v) for v in row] for row in cov]
    if len(s) != 3 or any(len(r) != 3 for r in s):
        raise ValueError("A 3 by 3 covariance matrix is required")
    if any(s[i][j] != s[j][i] for i in range(3) for j in range(3)):
        raise ValueError("Covariance must be symmetric")
    if not (s[0][0] > 0 and s[0][0]*s[1][1]-s[0][1]**2 > 0 and det3(s) > 0):
        raise ValueError("Covariance must be strictly positive definite")
    return s


def score_squared(data, cov):
    """Exact squared Mahalanobis distance to the relaxed three-point locus."""
    d = list(map(fraction, data))
    if len(d) != 3:
        raise ValueError("Three pairwise distance estimates are required")
    s = validate_covariance(cov)
    j = max(range(3), key=lambda k: d[k])
    return min((d[j]-d[k])**2/(s[j][j]+s[k][k]-2*s[j][k])
               for k in range(3) if k != j)


def sqrt_bounds(x, digits=36):
    x = fraction(x)
    if x < 0:
        raise ValueError("negative square root")
    scale = 10**digits
    n = isqrt(x.numerator*scale*scale//x.denominator)
    lo = F(n, scale)
    return lo, lo if lo*lo == x else F(n+1, scale)


def atan_bounds(inv, terms=64):
    x = F(1, inv)
    total = sum(((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(terms)), F(0))
    nxt = total + (-1)**terms*x**(2*terms+1)/F(2*terms+1)
    return min(total, nxt), max(total, nxt)


@lru_cache(maxsize=1)
def gaussian_constant_bounds():
    """Bounds for 1/sqrt(2*pi), using Machin's identity."""
    al, au = atan_bounds(5)
    bl, bu = atan_bounds(239)
    pl, pu = 16*al-4*bu, 16*au-4*bl
    sl, _ = sqrt_bounds(2*pl, 42)
    _, su = sqrt_bounds(2*pu, 42)
    return 1/su, 1/sl


def normal_cdf_bounds(x, epsilon=F(1, 10**28)):
    """Exact rational interval containing Phi(x), for any rational x.

    The two consecutive Taylor polynomials for exp(-t*t/2) bound the
    integrand; integration preserves the bounds.  No floating-point values
    enter this routine. Very large |x| can be slow.
    """
    x = fraction(x)
    if x < 0:
        lo, hi = normal_cdf_bounds(-x, epsilon)
        return 1-hi, 1-lo
    if x == 0:
        return F(1, 2), F(1, 2)
    cl, cu = gaussian_constant_bounds()
    term = x
    total = term
    k = 0
    while True:
        nxt = term*x*x*F(2*k+1, 2*(k+1)*(2*k+3))
        next_total = total + (-1)**(k+1)*nxt
        if cu*nxt <= epsilon:
            il, iu = max(F(0), min(total, next_total)), max(total, next_total)
            return max(F(0), F(1,2)+cl*il), min(F(1), F(1,2)+cu*iu)
        total, term, k = next_total, nxt, k+1


def uniform_pvalue_bounds(statistic):
    """Rigorous interval for the sharp uniform Gaussian p-value."""
    statistic = fraction(statistic)
    if statistic < 0:
        raise ValueError("negative statistic")
    if statistic == 0:
        return F(1), F(1)
    if statistic >= 144:
        phil, _ = normal_cdf_bounds(F(12))
        low,high=F(0),min(F(1),2*(1-phil))
        scale=10**24
        return F(0),F(-((-high.numerator*scale)//high.denominator),scale)
    rl, ru = sqrt_bounds(statistic)
    phil, _ = normal_cdf_bounds(rl)
    _, phiu = normal_cdf_bounds(ru)
    low,high=max(F(0),2*(1-phiu)),min(F(1),2*(1-phil))
    # Outward rational rounding keeps CLI output short while preserving enclosure.
    scale=10**24
    return F(low.numerator*scale//low.denominator,scale),F(-((-high.numerator*scale)//high.denominator),scale)


def bvn_tail_bounds(a, b, rho, cells=512):
    """Monotone normal-probability-coordinate Riemann bounds.

    In exact arithmetic the width is <= 1/cells. SciPy's special-function
    rounding is not enclosed; these are numerical draft results.
    """
    import numpy as np
    from scipy.special import ndtr, ndtri
    if isinstance(cells,bool) or not isinstance(cells,int) or cells<1:
        raise ValueError("cells must be a positive integer")
    if not all(np.isfinite(v) for v in (a,b,rho)):
        raise ValueError("finite thresholds and correlation required")
    if not (-1 < rho < 1):
        raise ValueError("nonsingular bivariate covariance required")
    start = float(ndtr(a))
    width = (1-start)/cells
    if width == 0:
        return 0., 0.
    u = np.linspace(start, 1., cells+1)
    if rho == 0:
        q = np.full(cells+1, ndtr(-b))
    else:
        q = ndtr((rho*ndtri(u)-b)/np.sqrt(1-rho*rho))
    lo = float(width*np.minimum(q[:-1], q[1:]).sum())
    hi = float(width*np.maximum(q[:-1], q[1:]).sum())
    return max(0.,lo), min(1.,hi)


def gaussian_tail_bounds(radius, mean, cov, cells=512):
    """Exact-law formula, evaluated by the numerical Riemann routine."""
    import numpy as np
    s, m = np.asarray(validate_covariance(cov),dtype=float), np.asarray(mean,dtype=float)
    if m.shape!=(3,) or not np.isfinite(m).all() or not np.isfinite(radius) or radius<0:
        raise ValueError("three finite means and a nonnegative finite radius required")
    lo = hi = 0.
    for j in range(3):
        k,l = [i for i in range(3) if i != j]
        va = s[j,j]+s[k,k]-2*s[j,k]
        vb = s[j,j]+s[l,l]-2*s[j,l]
        vc = s[k,k]+s[l,l]-2*s[k,l]
        aa,bb = np.sqrt(va),np.sqrt(vb)
        rho = (va+vb-vc)/(2*aa*bb)
        u,v = bvn_tail_bounds(radius-(m[j]-m[k])/aa,
                              radius-(m[j]-m[l])/bb, rho, cells)
        lo += u; hi += v
    return max(0.,lo), min(1.,hi)


def adaptive_pvalue(data, cov, beta=0.01, mesh=0.2, cells=512):
    """Berger--Boos option with a finite nuisance grid.

    Does not take the minimum with the uniform p-value: doing so would not
    follow from the separate level guarantees.  Special-function rounding
    remains outside this prototype's enclosure.
    """
    import numpy as np
    from scipy.special import ndtri
    if not (np.isfinite(beta) and 0<beta<1 and np.isfinite(mesh) and mesh>0):
        raise ValueError("require 0<beta<1 and positive finite mesh")
    if isinstance(cells,bool) or not isinstance(cells,int) or cells<1:
        raise ValueError("cells must be a positive integer")
    s=np.array(cov,dtype=float); d=np.array(data,dtype=float)
    validate_covariance(cov)
    if d.shape!=(3,) or not np.isfinite(d).all() or not np.isfinite(s).all():
        raise ValueError("finite data and covariance required for numerical adaptive option")
    a=np.array([[1.,0.,-1.],[0.,1.,-1.]])
    qinv=np.linalg.inv(a@s@a.T)
    contrasts=a@d
    radius=float(score_squared(data,cov))**0.5
    z=float(ndtri(1-beta/2))
    global_upper=0.; intervals=[]; grid_count=0; grid_error=0.
    for i in range(3):
        v=-a[:,i]
        kap=float(np.sqrt(v@qinv@v))
        xi=float(v@qinv@contrasts/kap)
        lower,upper=max(0.,xi-z),xi+z
        if upper < lower:
            intervals.append(None)
            continue
        n=max(1,int(np.ceil((upper-lower)/mesh)))
        nodes=np.linspace(lower,upper,n+1)
        spacing=(upper-lower)/n
        maximum=0.
        for h in nodes:
            mean=np.zeros(3); mean[i]=-h/kap
            _,pu=gaussian_tail_bounds(radius,mean,s,cells)
            maximum=max(maximum,pu)
        correction=spacing/(2*np.sqrt(2*np.pi))
        global_upper=max(global_upper,maximum+correction)
        grid_error=max(grid_error,correction)
        grid_count+=len(nodes)
        intervals.append([lower,upper])
    return {"p_upper_exact_special_function_model":min(1.,beta+global_upper),
            "beta":beta,"nuisance_grid_points":grid_count,
            "nuisance_grid_error_max":grid_error,
            "tail_quadrature_width_bound":3/cells,
            "standardized_gap_intervals":intervals,
            "floating_point_rounding_enclosed":False}


def site_score(counts):
    """Guarded squared gap among counts of uniquely matching pairs."""
    a,b,_ = sorted(counts)
    if not a+b or (a+b)**2 < sum(counts):
        return F(0)
    return F((b-a)**2,a+b)


def binomial_row(n):
    value = 1
    for i in range(n+1):
        yield i,value
        value = value*(n-i)//(i+1)


def site_tails(m, threshold):
    """Inclusive conditional tails indexed by the number of forced draws."""
    # For fixed h occurrences of type 3, count the eligible binary words.
    accepted = []
    num,den = threshold.numerator,threshold.denominator
    for h in range(m+1):
        total = 0
        for i,w in binomial_row(m-h):
            a,b,_ = sorted((i,m-h-i,h))
            if num == 0 or ((a+b)**2 >= m and den*(b-a)**2 >= num*(a+b)):
                total += w
        accepted.append(total)
    for j in range(m+1):
        numerator = sum(w*accepted[j+i] for i,w in binomial_row(m-j))
        yield F(numerator,3**(m-j))


def site_test(counts):
    if (len(counts) != 3 or any(type(x) is not int or x < 0 for x in counts)):
        raise ValueError("expected nonnegative integer counts for AB, AC and BC")
    t = site_score(counts)
    if not t:
        return t,F(1)
    return t,max(site_tails(sum(counts),t))


def matching_counts(seqs):
    if len(seqs) != 3 or not seqs[0] or len(set(map(len,seqs))) != 1:
        raise ValueError("provide three aligned DNA strings of equal positive length")
    if any(set(x.upper()) - set("ACGT") for x in seqs):
        raise ValueError("only unambiguous DNA sites are supported")
    result = [0,0,0]
    for a,b,c in zip(*(x.upper() for x in seqs)):
        if a == b == c:
            continue
        for i,match in enumerate((a==b,a==c,b==c)):
            result[i] += int(match)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data")
    parser.add_argument("--cov")
    parser.add_argument("--alpha",default="0.05")
    parser.add_argument("--adaptive",action="store_true")
    seq = parser.add_mutually_exclusive_group()
    seq.add_argument("--counts",type=int,nargs=3,metavar=("AB","AC","BC"))
    seq.add_argument("--sequences",nargs=3,metavar=("A","B","C"))
    args=parser.parse_args()
    if args.counts is not None or args.sequences is not None:
        if args.adaptive or args.data is not None or args.cov is not None:
            parser.error("Gaussian options cannot accompany site inputs")
        try:
            counts = args.counts if args.counts is not None else matching_counts(args.sequences)
            score,p = site_test(counts)
            alpha = F(args.alpha)
            if not 0 < alpha < 1:
                raise ValueError("alpha must lie in (0,1)")
        except (ValueError,ZeroDivisionError) as exc:
            parser.error(str(exc))
        print(json.dumps(dict(counts=counts,score=str(score),p_upper=str(p),
                              alpha=str(alpha),reject=p<=alpha),indent=2))
        return
    data=json.loads(args.data or "[6,3,2]",parse_float=str)
    cov=json.loads(args.cov or "[[1,0,0],[0,1,0],[0,0,1]]",parse_float=str)
    statistic=score_squared(data,cov)
    lo,hi=uniform_pvalue_bounds(statistic)
    alpha=F(args.alpha)
    if not 0<alpha<1:
        parser.error("alpha must lie strictly between 0 and 1")
    result={"model":"Gaussian distance estimate; known covariance; relaxed three-point null",
      "statistic_squared_exact":str(statistic),
      "uniform_pvalue_rational_lower":str(lo),"uniform_pvalue_rational_upper":str(hi),
      "uniform_pvalue_display":[float(lo),float(hi)],
      "reject_using_certified_upper":hi<=alpha,"alpha":str(alpha),
      "arithmetic":"Exact rational statistic and normal-tail enclosure"}
    if args.adaptive:
        result["adaptive_numerical_draft"]=adaptive_pvalue(data,cov)
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
