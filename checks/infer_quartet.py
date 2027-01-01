"""Quartet calibration for the continuous-gamma F81 model with invariant sites.

Input is a four-record aligned DNA FASTA or a CSV with columns pattern,count.
A certificate uses interval arithmetic. A point fit alone has no coverage label.
"""
import argparse
import csv
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path

import numpy as np
from mpmath import iv
from scipy.optimize import least_squares

DNA = 'ACGT'
PATTERNS = list(itertools.product(range(4), repeat=4))
PARTS = sorted((v for v in PATTERNS if all(b <= i and v[b] == b for i, b in enumerate(v))),
               key=lambda v: (-len(set(v)), v))
SPLITS = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 2, 1)]
# Parameter order is p, alpha, a, b, c, d, e. Rows give the path unions used for overlapping paths.
SPAN = np.array([[1,1,0,0,0], [0,0,1,1,0], [1,1,1,1,0], [1,0,1,0,1],
                 [1,1,1,0,1], [1,0,1,1,1], [1,1,1,1,1]], dtype=int)
LOCAL = [(0,0,2,3),(0,1,2,2),(0,0,2,2),(0,1,0,3),(0,0,0,3),(0,1,0,0),(0,0,0,0)]


def coarser(q, p):
    return all(q[i] == q[p[i]] for i in range(4))


def read_fasta(lines):
    records, names = [], []
    for line in lines:
        if line.startswith('>'):
            names.append(line[1:].strip()); records.append('')
        else:
            if not records:
                raise ValueError('expected FASTA header')
            records[-1] += line.upper()
    if not records or len(set(map(len,records))) != 1 or not records[0]:
        raise ValueError('all aligned sequences must have the same positive length')
    if not all(names) or len(set(names)) != len(names):
        raise ValueError('FASTA labels must be nonempty and unique')
    if any(base not in DNA for seq in records for base in seq):
        raise ValueError('alignment must contain only A,C,G,T')
    return names,records


def counts_from_file(path):
    lines = [s.strip() for s in Path(path).read_text().splitlines() if s.strip()]
    if not lines:
        raise ValueError('empty input')
    counts = dict.fromkeys(PATTERNS, 0)
    if lines[0].startswith('>'):
        names, records = read_fasta(lines)
        if len(records) != 4:
            raise ValueError('expected four sequences; use infer_tree.py for a larger tree')
        for column in zip(*records):
            counts[tuple(DNA.index(b) for b in column)] += 1
    else:
        names = ['1', '2', '3', '4']
        for row in csv.DictReader(lines):
            pattern, n = row['pattern'].strip().upper(), int(row['count'])
            if len(pattern) != 4 or any(b not in DNA for b in pattern) or n < 0:
                raise ValueError('invalid pattern or count')
            counts[tuple(DNA.index(b) for b in pattern)] += n
    if sum(counts.values()) == 0:
        raise ValueError('no sites')
    return names, counts


def relabel(p, order):
    blocks = [None]*4
    for i, taxon in enumerate(order):
        blocks[taxon] = p[i]
    return tuple(blocks.index(v) for v in blocks)


def observations(counts, delta, separate, intervals, known_pi=None):
    """Projection of an iid confidence box for the 256 labeled site cells."""
    n = sum(counts.values())
    if intervals:
        d = delta
        eps = iv.sqrt(iv.ln(iv.mpf(512)/d)/(2*n))
        raw = {u: iv.mpf(k)/n for u, k in counts.items()}
        def unit(x):
            lo, hi = max(0, x.a), min(1, x.b)
            if lo > hi:
                raise ValueError('empty intersection with the probability range')
            return iv.mpf([lo, hi])
        raw = {u: unit(x + iv.mpf([-eps.b,eps.b])) for u,x in raw.items()}
    else:
        raw = {u: k/n for u,k in counts.items()}
        def unit(x):
            return x
    m = [unit(sum(v for u,v in raw.items() if u[0] == i)) for i in range(4)]
    pi = m
    if known_pi is not None:
        pi = ([iv.mpf(x.numerator)/x.denominator for x in known_pi] if intervals
              else [float(x) for x in known_pi])
    elif separate:
        joint = [[sum(v for u,v in raw.items() if u[:2] == (i,j)) for j in range(4)] for i in range(4)]
        odds = [1]
        for i in (1,2,3):
            k = next(k for k in range(4) if k not in (0,i))
            if not (joint[0][k] > 0):
                raise ValueError('pair data insufficient to resolve variable-site composition')
            odds.append(joint[i][k]/joint[0][k])
        pi = [unit(x/sum(odds)) for x in odds]
    if not all(w > 0 for w in pi):
        raise ValueError('a variable-site base frequency has no positive lower bound')
    weights = {}
    for p in PARTS:
        value = raw[p]
        if len(set(p)) == 1 and separate:
            value = value - m[p[0]] + pi[p[0]]
        for q, wt in weights.items():
            if coarser(p,q):
                value -= wt * math.prod(pi[p[i]] for i in sorted(set(q)))
        diag = math.prod(pi[i] for i in sorted(set(p)))
        weights[p] = unit(value/diag)
    H = {p: unit(sum(w for q,w in weights.items() if coarser(q,p))) for p in PARTS}
    return pi, m, H


def forward_jac(x):
    p, alpha = x[:2]
    length = SPAN @ x[2:]
    logu = np.log1p(length)
    power = np.exp(-alpha*logu)
    dx = -(1-p)*alpha*power/(1+length)
    return p+(1-p)*power, np.column_stack((1-power,-(1-p)*power*logu,dx[:,None]*SPAN))


def fit(values):
    """Multi-start numerical point fit. Bounds express the physical domain."""
    def residual(v):
        return forward_jac(v)[0]-values
    def jac(v):
        return forward_jac(v)[1]
    best = None
    for alpha in (1., .4, 3., 10.):
        for p in (0.02, max(.001, .7*min(values))):
            if p >= 1:
                continue
            initial = np.array([p,alpha]+[.3/alpha]*5)
            ans = least_squares(residual,initial,jac=jac,bounds=([0,1e-12]+[0]*5,[1]+[np.inf]*6),
                                x_scale='jac',max_nfev=1200,gtol=2e-14,ftol=2e-14,xtol=2e-14)
            if best is None or ans.cost < best.cost:
                best = ans
            if np.max(np.abs(ans.fun)) < 5e-14:
                return ans
    return best


def interval_map(x):
    p,alpha = x[:2]; values, jac = [], []
    for row in SPAN:
        u = 1+sum(x[j+2] for j in np.flatnonzero(row))
        if u.a <= 0:
            raise ValueError('box crosses the logarithm boundary')
        power = iv.exp(-alpha*iv.ln(u))
        speed = -(1-p)*alpha*power/u
        values.append(p+(1-p)*power)
        jac.append([1-power,-(1-p)*power*iv.ln(u)] + [speed if flag else 0 for flag in row])
    return values, jac


def certify(center, ybox):
    # Float fitting only selects a box and a preconditioner; interval operations
    # below validate them independently. A float denotes its exact binary value.
    n = len(center)
    try:
        B = np.linalg.inv(forward_jac(center)[1]).tolist()
    except np.linalg.LinAlgError:
        return None
    if not np.isfinite(B).all():
        return None
    B = [[iv.mpf(x) for x in row] for row in B]
    c = list(map(iv.mpf,center.tolist()))
    fc,_ = interval_map(c)
    residuals = [iv.fabs(sum(B[i][k]*(fc[k]-ybox[k]) for k in range(n))).b for i in range(n)]
    for factor in (1.05,1.2,1.5,2.,3.,5.,8.):
        radii = [max(float(err)*factor,1e-14) for err in residuals]
        if not all(map(math.isfinite,radii)):
            continue
        radii = list(map(iv.mpf,radii))
        box = [v+iv.mpf([-r.b,r.b]) for v,r in zip(c,radii)]
        if box[1].a <= 0 or box[0].b >= 1 or any(v.a <= 0 for v in box[2:]):
            continue
        _,jbox = interval_map(box)
        q = max(sum(iv.fabs(int(i==j)-sum(B[i][k]*jbox[k][j] for k in range(n))).b*radii[j]/radii[i]
                    for j in range(n)) for i in range(n))
        if q.b < 1 and all((err/r+q).b < 1 for err,r in zip(residuals,radii)):
            def outer(v):
                return [math.nextafter(float(v.a),-math.inf),math.nextafter(float(v.b),math.inf)]
            return {'parameter_intervals': [outer(v) for v in box], 'contraction_upper':outer(q)[1]}
    return None


def topology_contrasts(counts, pi):
    """Three normalized four-leaf contrasts; the population values are exact split masses."""
    f = [1/pi[0], -1/pi[1], 0, 0]
    g = [0, 0, 1/pi[2], -1/pi[3]]
    denom = sum(counts.values())*(1/pi[0]+1/pi[1])*(1/pi[2]+1/pi[3])
    return [sum(n*f[u[a]]*f[u[b]]*g[u[c]]*g[u[d]] for u,n in counts.items() if n)/denom
            for a,b,c,d in SPLITS]


def topology_certificate(counts, delta, known_pi):
    """Uniform simultaneous sign tests, including the zero score on star quartets."""
    n = sum(counts.values())
    if known_pi is None:
        m = [iv.mpf(sum(v for u,v in counts.items() if u[0]==i))/n for i in range(4)]
        t = iv.sqrt(iv.ln(iv.mpf(16)/delta)/(2*n))
        pi = [iv.mpf([max(0,(x-t).a), min(1,(x+t).b)]) for x in m]
        if any(x.a <= 0 for x in pi):
            return [False]*3
        logterm = iv.ln(iv.mpf(12)/delta)
    else:
        pi = [iv.mpf(x.numerator)/x.denominator for x in known_pi]
        logterm = iv.ln(iv.mpf(6)/delta)
    # The normalized contribution of any one site has magnitude at most B.
    first_max = 1/min(pi[0].a,pi[1].a)
    second_max = 1/min(pi[2].a,pi[3].a)
    B = (first_max*second_max)**2/((1/pi[0]+1/pi[1])*(1/pi[2]+1/pi[3]))
    radius = B*iv.sqrt(2*logterm/n)
    return [bool(y.a > radius.b) for y in topology_contrasts(counts,pi)]


def infer(names,counts,delta,separate,known_pi=None,topology_only=False):
    if separate and known_pi is None and topology_only:
        raise ValueError('topology-only mode with separate compositions requires --frequencies')
    if topology_only:
        n = sum(counts.values())
        pi = ([float(x) for x in known_pi] if known_pi is not None else
              [sum(v for u,v in counts.items() if u[0]==i)/n for i in range(4)])
        if min(pi) <= 0:
            raise ValueError('a base is absent at the first leaf; the frequency estimate is singular')
    else:
        pi, m, H = observations(counts,delta,separate,False,known_pi)
    scores = topology_contrasts(counts,pi)
    idx = int(np.argmax(scores)); order = SPLITS[idx]
    # Reserve half the failure budget for each certificate if both are used.
    fast = topology_only or not separate or known_pi is not None
    confidence_delta = iv.mpf(str(delta))
    fast_delta = confidence_delta if topology_only else confidence_delta/2
    moment_delta = confidence_delta/2 if fast else confidence_delta
    decisive = topology_certificate(counts,fast_delta,known_pi) if fast else [False]*3
    if topology_only:
        return {'sites':sum(counts.values()), 'split_order':[names[i] for i in order],
                'contrast_scores':scores, 'topology_certified':decisive[idx], 'confidence':1-delta}
    indices = [relabel(p,order) for p in LOCAL]
    ans = fit(np.array([H[j] for j in indices]))
    result = {'sites':sum(counts.values()), 'split_order':[names[i] for i in order],
              'parameter_names':['p','alpha','a','b','c','d','e'],
              'point_estimate':ans.x.tolist(), 'variable_frequencies':pi,
              'sup_moment_residual':float(np.max(np.abs(ans.fun))),
              'contrast_scores':scores, 'topology_certified':decisive[idx], 'parameter_certificate':None, 'confidence':1-delta}
    if separate and ans.x[0]>0:
        result['invariant_frequencies_estimate'] = [v+(w-v)/ans.x[0] for v,w in zip(pi,m)]
    try:
        _,_,bands = observations(counts,moment_delta,separate,True,known_pi)
        result['topology_certified'] = decisive[idx] or bool(bands[indices[2]].a > bands[indices[-1]].b)
        if result['topology_certified']:
            result['parameter_certificate'] = certify(ans.x, [bands[j] for j in indices])
    except (ValueError, ZeroDivisionError):
        pass
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alignment', help='four-record DNA FASTA or pattern,count CSV')
    parser.add_argument('--delta',type=float,default=.05,help='simultaneous error probability')
    parser.add_argument('--separate',action='store_true',help='allow separate invariant-site frequencies')
    parser.add_argument('--topology-only',action='store_true',help='skip gamma-rate fitting; test the split only')
    parser.add_argument('--frequencies',help='known positive A,C,G,T frequencies, e.g. 1/4,1/4,1/4,1/4')
    args = parser.parse_args()
    if not 0 < args.delta < 1:
        parser.error('delta must be in (0,1)')
    iv.dps = 50
    try:
        pi = [Fraction(s.strip()) for s in args.frequencies.split(',')] if args.frequencies else None
        if pi is not None and (len(pi)!=4 or min(pi)<=0 or sum(pi)!=1):
            raise ValueError('known frequencies must be four positive numbers summing to one')
        print(json.dumps(infer(*counts_from_file(args.alignment),args.delta,args.separate,pi,args.topology_only),
                         indent=2,allow_nan=False))
    except (ValueError, FloatingPointError, ZeroDivisionError) as exc:
        parser.exit(2, f'Inference failed: {exc}\n')

if __name__ == '__main__':
    main()
