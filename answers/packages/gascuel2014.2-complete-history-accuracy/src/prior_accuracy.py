#!/usr/bin/env python3
"""Exact complete-history MAP success for arbitrary binary root priors.

The root prior alpha is P(root = 0). All leaf states are observed. Every edge
flips independently with common probability p in [0,1/2]. The objective
requires all hidden internal states to be jointly correct.

The root split suffices for logarithmic evaluation. For heterogeneous
transitions, tree_accuracy accepts a binary tree of stochastic matrices.
"""
from fractions import Fraction


def leaves(tree):
    return 1 if tree is None else leaves(tree[0]) + leaves(tree[1])


def histogram(tree, t):
    """Five gap weights ordered -2,-1,0,1,2.

    Leaf entries -1 and +1 are only sign sentinels, not incompatible
    root assignments. At a fork, all indices are actual root cost gaps.
    """
    if tree is None:
        return (0, 1, 0, 1, 0)
    a, b = histogram(tree[0], t), histogram(tree[1], t)
    an, a0, ap = a[0] + a[1], a[2], a[3] + a[4]
    bn, b0, bp = b[0] + b[1], b[2], b[3] + b[4]
    return (an*bn,
            an*b0+a0*bn,
            a0*b0+t*(an*bp+ap*bn),
            ap*b0+a0*bp,
            ap*bp)


def prior_accuracy(tree, p, alpha):
    """Exact Bayes success, with None the observed single-leaf tree."""
    p, alpha = Fraction(p), Fraction(alpha)
    if not 0 <= p <= Fraction(1, 2):
        raise ValueError("p must be in [0,1/2]")
    if not 0 <= alpha <= 1:
        raise ValueError("alpha must be in [0,1]")
    if tree is None:
        return Fraction(1)
    t = p/(1-p)
    h = histogram(tree, t)
    beta = 1-alpha
    value = (h[0]*max(alpha*t*t, beta)
             + h[1]*max(alpha*t, beta)
             + h[2]*max(alpha, beta)
             + h[3]*max(alpha, beta*t)
             + h[4]*max(alpha, beta*t*t))
    return (1-p)**(2*(leaves(tree)-1))*value


def uniform_recurrence(n, p):
    p = Fraction(p)
    if n == 1:
        return Fraction(1)
    older, newer = Fraction(1), 1-p
    for _ in range(3, n+1):
        older, newer = newer, (1-p)**2*newer+2*p*(1-p)**3*older
    return newer


def split_accuracy(i, j, p, alpha):
    """Exact Bayes success from positive child sizes in logarithmically many operations."""
    if any(type(k) is not int or k < 1 for k in (i,j)):
        raise ValueError("Both child sizes must be positive integers")
    p, alpha = Fraction(p), Fraction(alpha)
    if not 0 <= p <= Fraction(1,2) or not 0 <= alpha <= 1:
        raise ValueError("Invalid root or edge probability")
    t = p/(1-p)
    m = max(alpha,1-alpha)
    def combine(x,y):
        a,b = x
        c,d = y
        return (a*c+a*d+b*c,b*d+2*t*a*c)
    def power(k):
        x,y = (0,1),(1,0)
        while k:
            if k % 2:
                x = combine(x,y)
            k //= 2
            if k:
                y = combine(y,y)
        return x
    left,right = power(i),power(j)
    a,b = combine(left,right)
    g = max(1,m*(1+t))
    loss = g-max(1,m*(1+t*t))
    return (1-p)**(2*(i+j-1)) * (a*g+b*m-left[0]*right[0]*loss)


def tree_accuracy(tree, prior, *, event=None, epsilon=None):
    """Average optimal success for complete states or one specified edge event.

    A fork is ((left_matrix, left_tree), (right_matrix, right_tree)).
    A leaf is None. Supply a prior vector. Matrix rows are parental states.
    An event is (path, K) with path a nonempty tuple of child indices.
    K[i][j] is the joint transition and event probability given parent i.
    Positive epsilon gives a lower estimate within relative error epsilon.
    """
    from collections import Counter
    from functools import cache
    prior = tuple(map(Fraction,prior))
    if not prior or min(prior)<0 or sum(prior)!=1:
        raise ValueError("Invalid prior")
    k = len(prior)
    states = range(k)
    def matrix(rows):
        a = tuple(tuple(map(Fraction,row)) for row in rows)
        if len(a)!=k or any(len(row)!=k or min(row)<0 for row in a):
            raise ValueError("Invalid transition dimensions or weights")
        return a
    target, kernel = (None,None) if event is None else (tuple(event[0]),matrix(event[1]))
    if event is not None and (not target or any(type(i)!=int or i not in (0,1) for i in target)):
        raise ValueError("The event must specify an edge")
    def prepare(node, path):
        if node is None:
            if target is not None and target[:len(path)] == path and path!=target:
                raise ValueError("Event path extends beyond a leaf")
            return None,0
        if len(node)!=2:
            raise ValueError("Expected a binary fork")
        children, count = [],1
        for i,(trans,child) in enumerate(node):
            pth = path+(i,)
            trans = matrix(trans)
            if any(sum(row)!=1 for row in trans):
                raise ValueError("Nonstochastic transition")
            if pth==target:
                rest = tuple(tuple(trans[s][u]-kernel[s][u] for u in states) for s in states)
                if any(min(row)<0 for row in rest):
                    raise ValueError("Event exceeds transition probability")
                channels = (kernel,rest)
            else:
                channels = (trans,) if event is None else (trans,trans)
            sub, size = prepare(child,pth)
            children.append((channels,sub))
            count += size
        return children,count
    root,nodes = prepare(tree,())
    if epsilon is not None:
        epsilon = Fraction(epsilon)
        if not 0 < epsilon <= Fraction(1,2):
            raise ValueError("epsilon must lie in (0,1/2]")
    r = 1-epsilon/nodes if nodes and epsilon is not None else None
    @cache
    def quantize(x):
        if r is None or x==0 or x==1:
            return x
        low,high = 0,1
        while r**high>x:
            low,high = high,2*high
        while high-low>1:
            mid = (low+high)//2
            if r**mid>x:
                low = mid
            else:
                high = mid
        return r**high
    width = 1 if event is None else 2
    reduce = max if event is None else sum
    def propagate(channels,rows):
        return tuple(tuple(reduce(mat[s][u]*v[u] for u in states) for s in states)
                     for mat,v in zip(channels,rows))
    def messages(node):
        if node is None:
            return Counter((tuple(Fraction(int(i==x)) for i in states),)*width for x in states)
        def lift(pair):
            mat,sub = pair
            return [(propagate(mat,v),w) for v,w in messages(sub).items()]
        left,right = map(lift,node)
        out = Counter()
        for a,b in left:
            for c,d in right:
                key = tuple(tuple(quantize(x*y) for x,y in zip(v,w)) for v,w in zip(a,c))
                out[key] += b*d
        return out
    def finish(rows):
        return max(reduce(prior[i]*v[i] for i in states) for v in rows)
    return sum(mult*finish(rows) for rows,mult in messages(root).items())


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", choices=("balanced4","comb4"))
    parser.add_argument("p", type=Fraction)
    parser.add_argument("alpha", type=Fraction)
    args=parser.parse_args()
    tree = ((None,None),(None,None)) if args.shape=="balanced4" else (None,(None,(None,None)))
    print(prior_accuracy(tree,args.p,args.alpha))
