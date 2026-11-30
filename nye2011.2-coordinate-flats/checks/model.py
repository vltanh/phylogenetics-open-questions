"""Exact rational moments and centered coordinate-flat PCA on products of spiders.

Data: a nonempty list of (positive rational weight, tuple of (ray, radius)).
All observations have the same number of coordinates; each factor has >= 2 rays.
The program returns optimal exactly-s-dimensional, Fréchet-centered *coordinate* flats.
It makes no claim about unrestricted geodesically convex surfaces.
"""
from fractions import Fraction as Q
from itertools import combinations


def analyze(data, ray_counts):
    m = len(ray_counts)
    if any(k < 2 for k in ray_counts) or not data or m < 1:
        raise ValueError('nonempty data and >=2 rays per factor are required')
    W = sum((Q(w) for w, _ in data), Q(0))
    if W <= 0:
        raise ValueError('positive total weight required')
    if any(Q(w) < 0 or len(xs) != m or any(not 0 <= j < ray_counts[h] or Q(r) < 0 for h,(j,r) in enumerate(xs)) for w,xs in data):
        raise ValueError('invalid data')
    # One pass over observations and factors: O(n*m + sum(ray_counts)).
    first=[[Q(0)]*k for k in ray_counts]
    second=[[Q(0)]*k for k in ray_counts]
    for weight, xs in data:
        w=Q(weight)
        for h,(j,radius) in enumerate(xs):
            r=Q(radius)
            first[h][j]+=w*r
            second[h][j]+=w*r*r
    factors=[]
    for h,k in enumerate(ray_counts):
        A=first[h]
        S=second[h]
        total=sum(S, Q(0))
        b=[2*x-sum(A,Q(0)) for x in A]
        d=max([Q(0)]+b)
        center_ray=next((j for j,x in enumerate(b) if x>0),None)
        assert center_ray is None or sum(x>0 for x in b)==1
        center_radius=d/W
        eligible=[pair for pair in combinations(range(k),2) if center_ray is None or center_ray in pair]
        top=max(sum(S[j] for j in pair) for pair in eligible)
        pairs=[pair for pair in eligible if sum(S[j] for j in pair)==top]
        gain=top-d*d/W
        assert gain>=0
        factors.append(dict(A=A,S=S,b=b,d=d,center_ray=center_ray,center_radius=center_radius,
                            Q=total,F=total-d*d/W,eligible=eligible,top_pairs=pairs,best=top,gain=gain))
    return factors


def fit(data,ray_counts,s):
    fs=analyze(data,ray_counts)
    if s < 0 or s > len(fs):
        raise ValueError('invalid rank')
    order=sorted(range(len(fs)),key=lambda h:(-fs[h]['gain'],h))
    active=tuple(order[:s])
    risk=sum((f['F'] for f in fs),Q(0))-sum((fs[h]['gain'] for h in active),Q(0))
    return dict(loss=risk,active=active,pairs=tuple(fs[h]['top_pairs'][0] for h in active),
                centers=tuple((f['center_ray'],f['center_radius']) for f in fs),factors=fs)


def sqdist(point,center):
    j,r=point
    c,t=center
    return (Q(r)-t)**2 if c is not None and j==c else (Q(r)+t)**2


def direct_loss(data,centers,active_pairs):
    total=Q(0)
    for w,xs in data:
        for h,(j,r) in enumerate(xs):
            if h in active_pairs:
                res=Q(0) if j in active_pairs[h] else Q(r)**2
            else:
                res=sqdist((j,r),centers[h])
            total+=Q(w)*res
    return total


def directly_optimize(data,ray_counts,s):
    fs=analyze(data,ray_counts)
    centers=[(f['center_ray'],f['center_radius']) for f in fs]
    best=None
    for active in combinations(range(len(fs)),s):
        for pair_choice in __import__('itertools').product(*(fs[h]['eligible'] for h in active)):
            pairs=dict(zip(active,pair_choice))
            v=direct_loss(data,centers,pairs)
            if best is None or v<best:best=v
    return best


def critical_example(n0,n1,n2):
    """Three-atom repeated observations; critical proportions are (4/5,1/10,1/10)."""
    data=[(Q(n0),((0,Q(5,2)),)),(Q(n1),((1,Q(10)),)),(Q(n2),((2,Q(10)),))]
    return fit(data,[3],1)
