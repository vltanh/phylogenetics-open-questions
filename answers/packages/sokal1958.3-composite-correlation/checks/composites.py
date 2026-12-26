"""Sharp composite-correlation bounds and exact rational target feasibility."""
from fractions import Fraction as F
from math import sqrt


def variance_bounds(size, interval):
    """Bounds for the raw mean variance; a singleton has unit variance."""
    if not isinstance(size,int) or size < 1:
        raise ValueError("group sizes must be positive integers")
    if size == 1:
        return F(1),F(1)
    a,b = map(F,interval)
    if not -1 <= a <= b <= 1:
        raise ValueError("invalid within-group correlation interval")
    return max(F(0),(1+(size-1)*a)/size),(1+(size-1)*b)/size


def positive_semidefinite(matrix):
    a = [list(map(F,row)) for row in matrix]
    while a:
        pivot = a[0][0]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(a[0]):
                return False
            a = [r[1:] for r in a[1:]]
        else:
            a = [[a[i][j]-a[i][0]*a[0][j]/pivot for j in range(1,len(a))]
                 for i in range(1,len(a))]
    return True


def attain(target, sizes, within, between):
    """Return exact rational group-mean variances, or None if impossible.

    A target of rational group correlations, a within interval per group
    (ignored for singletons), and {(i,j):(low,high)} for all i<j are required.
    The witness has off-diagonal raw entries C_ij sqrt(v_i*v_j).
    """
    p = len(sizes)
    if len(within) != p or len(target) != p or any(len(row) != p for row in target):
        raise ValueError("inconsistent dimensions")
    c = [list(map(F,row)) for row in target]
    if any(c[i][i] != 1 or any(c[i][j] != c[j][i] for j in range(i)) for i in range(p)):
        return None
    if not positive_semidefinite(c):
        return None
    arcs = []
    def bound(i,j,lower,upper):
        # Even index is +log sigma, odd index is -log sigma.
        if upper <= 0 or lower > upper:
            return False
        arcs.extend(((2*j+1,2*i,upper),(2*i+1,2*j,upper)))
        if lower > 0:
            arcs.extend(((2*i,2*j+1,1/lower),(2*j,2*i+1,1/lower)))
        return True
    for i,n in enumerate(sizes):
        if not bound(i,i,*variance_bounds(n,within[i])):
            return None
        for j in range(i):
            a,b = map(F,between[j,i])
            if not -1 <= a <= b <= 1:
                raise ValueError("invalid between-group correlation interval")
            if c[i][j] == 0:
                if not a <= 0 <= b:
                    return None
            else:
                x,y = a/c[i][j],b/c[i][j]
                if not bound(i,j,min(x,y),max(x,y)):
                    return None
    # Multiplicative Bellman-Ford from an implicit zero-length super-source.
    # Snapshot iterations bound every label by paths of at most h edges.
    h = [F(1)]*(2*p)
    for _ in range(2*p):
        new = h.copy()
        for u,v,m in arcs:
            new[v] = min(new[v],m*h[u])
        if new == h:
            break
        h = new
    else:
        if p:
            return None
    return [h[2*i]/h[2*i+1] for i in range(p)]


def two_group_upper(m,k,a,b,c):
    """Display the sharp upper envelope when 0<=a,b,c<=1."""
    if not 0 <= min(a,b,c) <= max(a,b,c) <= 1:
        raise ValueError("nonnegative thresholds up to one required")
    x,_ = variance_bounds(m,(a,1))
    y,_ = variance_bounds(k,(b,1))
    return min(1,c/sqrt(float(x*y)))


def merge(correlations, children, new):
    """Update the active dense, normalized Gram dictionary in place.

    Current group labels are dictionary keys. The group is chosen upstream.
    """
    if len(children) < 2 or len(set(children)) != len(children):
        raise ValueError("a merge needs at least two distinct active labels")
    if new in correlations or any(v not in correlations for v in children):
        raise ValueError("unknown child or reused active label")
    norm2 = sum(correlations[a][b] for a in children for b in children)
    if norm2 <= 0:
        raise ValueError("the composite has zero variance or input is invalid")
    scale = sqrt(norm2)
    members = set(children)
    others = [v for v in correlations if v not in members]
    row = {v:sum(correlations[v][a] for a in children)/scale for v in others}
    for v in others:
        for a in children:
            del correlations[v][a]
        correlations[v][new] = row[v]
    for a in children:
        del correlations[a]
    row[new] = 1
    correlations[new] = row


def repair(parents, levels):
    """Least upward-only and uniform minimax monotone heights, in parent-first order."""
    if len(parents) != len(levels):
        raise ValueError("length mismatch")
    peak = []
    for i,(parent,y) in enumerate(zip(parents,levels)):
        if parent is None:
            peak.append(y)
        elif 0 <= parent < i:
            peak.append(max(peak[parent],y))
        else:
            raise ValueError("parents must precede children")
    err = max((v-y for v,y in zip(peak,levels)),default=0)/2
    # With correlations in [-1,1], clipping preserves optimality.
    return peak,[max(-1,v-err) for v in peak],err
