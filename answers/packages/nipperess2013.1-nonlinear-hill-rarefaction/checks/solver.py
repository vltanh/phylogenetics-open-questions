"""Exact nonlinear Hill rarefaction: floating q=1, rational q=2.

Nodes: {"length": rational string/number, "count": nonnegative int} or
{"length": rational, "children": [nodes]}; include root length (usually zero).
Clock mode requires common positive depth; --nonclock uses sample mean depth. Only Python stdlib.
"""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction
from math import comb, exp, log, lcm
from dataclasses import dataclass
import argparse, json

@dataclass(frozen=True)
class Node:
    length: Fraction
    count: int = 0
    children: tuple['Node', ...] = ()

    @property
    def size(self):
        return sum(c.size for c in self.children) if self.children else self.count


def read_tree(obj):
    length = Fraction(str(obj.get('length', 0)))
    if length < 0:
        raise ValueError('branch lengths must be nonnegative')
    if 'children' in obj:
        children = tuple(read_tree(c) for c in obj['children'])
        if not children or 'count' in obj:
            raise ValueError('an internal node needs children and no count')
        return Node(length, children=children)
    count = obj.get('count', 0)
    if not isinstance(count, int) or isinstance(count, bool) or count < 0:
        raise ValueError('counts must be nonnegative integers')
    return Node(length, count=count)


def depth(t):
    if t.length < 0:
        raise ValueError('branch lengths must be nonnegative')
    if not t.children:
        return t.length
    ds = [depth(c) for c in t.children]
    if len(set(ds)) != 1:
        raise ValueError('the Hill normalization requires an ultrametric tree')
    return t.length + ds[0]


def validate(t, m):
    h = depth(t)
    if h <= 0 or not 1 <= m <= t.size:
        raise ValueError('require positive depth and 1 <= m <= population size')
    return h


def shannon_moment(t, m, r=1.0):
    """Exact real-arithmetic formula evaluated in floating point; not a certificate."""
    height = validate(t, m)
    work = 0
    choose_cache = {}
    def choose(n, k):
        key = n, k
        if key not in choose_cache:
            choose_cache[key] = comb(n, k)
        return choose_cache[key]
    def factor(node, k):
        h = 0.0 if k == 0 else -(k / m) * log(k / m)
        return exp(r * float(node.length / height) * h)
    def visit(node):
        nonlocal work
        if not node.children:
            return [factor(node, k) for k in range(min(m, node.count) + 1)]
        out = [1.0]
        left_size = 0
        for child in node.children:
            rhs = visit(child)
            right_size = child.size
            new = [0.0] * min(m + 1, len(out) + len(rhs) - 1)
            for i, a in enumerate(out):
                for j, b in enumerate(rhs[:m + 1 - i]):
                    # Normalize each row before floating conversion: unnormalized
                    # binomial coefficients can overflow even when the answer is small.
                    prob = float(Fraction(choose(left_size, i) * choose(right_size, j),
                                          choose(left_size + right_size, i + j)))
                    new[i + j] += prob * a * b
                    work += 1
            out = new
            left_size += right_size
        return [a * factor(node, k) for k, a in enumerate(out)]
    return visit(t)[m], work


def integer_tree(t):
    def denominators(node):
        yield node.length.denominator
        for child in node.children:
            yield from denominators(child)
    scale = lcm(*denominators(t))
    def rescale(node):
        return Node(Fraction(node.length * scale), node.count,
                    tuple(rescale(c) for c in node.children))
    return rescale(t), scale


def collision_distribution(t, m):
    """Return (integer score -> number of labelled subsets, integer height, work).

    A score is sum_e L_e K_e^2 after common integer scaling of lengths.
    Convolution uses dictionaries so equal scores merge immediately.
    """
    validate(t, m)
    it, _ = integer_tree(t)
    height = int(depth(it))
    work = 0
    def visit(node):
        nonlocal work
        length = int(node.length)
        if not node.children:
            return [{length * k * k: comb(node.count, k)}
                    for k in range(min(m, node.count) + 1)]
        out = [{0: 1}]
        for child in node.children:
            rhs = visit(child)
            new = [defaultdict(int) for _ in range(min(m + 1, len(out) + len(rhs) - 1))]
            for i, a in enumerate(out):
                for j, b in enumerate(rhs[:m + 1 - i]):
                    dest = new[i + j]
                    for u, x in a.items():
                        for v, y in b.items():
                            dest[u + v] += x * y
                            work += 1
            out = new
        return [{s + length * k * k: w for s, w in row.items()}
                for k, row in enumerate(out)]
    result = visit(it)[m]
    assert sum(result.values()) == comb(t.size, m)
    assert all(height * m <= s <= height * m * m for s in result)
    return dict(sorted(result.items())), height, work


def inverse_simpson_moments(t, m):
    counts, height, work = collision_distribution(t, m)
    total = comb(t.size, m)
    moments = [sum((Fraction(w, total) * Fraction(height*m*m, score)**r
                    for score, w in counts.items()), Fraction()) for r in (1, 2)]
    return {'mean': moments[0], 'variance': moments[1] - moments[0]**2,
            'second_moment': moments[1], 'score_states': len(counts), 'pair_products': work}


def run(t, m):
    a, work = shannon_moment(t, m, 1)
    b, _ = shannon_moment(t, m, 2)
    return {'population': t.size, 'sample_size': m,
            'labelled_subsets': str(comb(t.size, m)),
            'q1': {'mean_float': a, 'variance_float': b-a*a,
                   'pair_products_per_moment': work},
            'q2': {k: str(v) if isinstance(v, Fraction) else v
                   for k, v in inverse_simpson_moments(t, m).items()}}



def validate_general(t, m):
    """Every observed tip needs positive root distance; no common depth is required."""
    if not 1 <= m <= t.size:
        raise ValueError('require 1 <= m <= population size')
    def visit(node, distance):
        if node.length < 0:
            raise ValueError('branch lengths must be nonnegative')
        distance += node.length
        if node.children:
            for child in node.children:
                visit(child, distance)
        elif node.count and distance <= 0:
            raise ValueError('every observed tip must have positive root distance')
    visit(t, Fraction())


def general_collision_distribution(t, m):
    """Packed exact joint distribution of S1=sum L*K and S2=sum L*K².

    J=B*S1+S2 and B=1+m²*sum L guarantee S1=J//B, S2=J%B.
    Returns histogram, radix, sparse pair-product count.
    """
    validate_general(t, m)
    it, _ = integer_tree(t)
    def length_sum(node):
        return int(node.length) + sum(length_sum(c) for c in node.children)
    radix = 1 + m*m*length_sum(it)
    work = 0
    def visit(node):
        nonlocal work
        length = int(node.length)
        if not node.children:
            return [{length*(radix*k+k*k): comb(node.count,k)}
                    for k in range(min(m,node.count)+1)]
        out = [{0:1}]
        for child in node.children:
            rhs = visit(child)
            new = [defaultdict(int) for _ in range(min(m+1,len(out)+len(rhs)-1))]
            for i,a in enumerate(out):
                for j,b in enumerate(rhs[:m+1-i]):
                    for u,x in a.items():
                        for v,y in b.items():
                            new[i+j][u+v] += x*y
                            work += 1
            out = new
        return [{z+length*(radix*k+k*k):w for z,w in row.items()}
                for k,row in enumerate(out)]
    out = dict(sorted(visit(it)[m].items()))
    assert sum(out.values()) == comb(t.size,m)
    assert all(z//radix > 0 and z%radix > 0 for z in out)
    return out,radix,work


def general_inverse_simpson_moments(t, m):
    hist,radix,work = general_collision_distribution(t,m)
    total=comb(t.size,m)
    moments=[sum((Fraction(w,total)*Fraction(m*(z//radix),z%radix)**r
                  for z,w in hist.items()),Fraction()) for r in (1,2)]
    return {'mean':moments[0], 'variance':moments[1]-moments[0]**2,
            'second_moment':moments[1], 'score_states':len(hist), 'pair_products':work}


def general_shannon_moment(t, m, r=1.0):
    """Conditioned exact formula, evaluated in floating point (not interval certified).

    Each polynomial row is divided by its subtree binomial normalizer.
    The outer loop is pseudopolynomial in scaled total length, not O(V*m²).
    """
    validate_general(t, m)
    it, _ = integer_tree(t)
    def length_sum(node):
        return int(node.length) + sum(length_sum(c) for c in node.children)
    bound = m * length_sum(it)
    work = 0
    cache = {}
    def choose(n, k):
        if (n,k) not in cache: cache[n,k] = comb(n,k)
        return cache[n,k]
    def conditioned(target):
        def factor(node, k):
            h = 0.0 if k == 0 else -(k/m)*log(k/m)
            return exp(r * int(node.length) * m / target * h)
        def visit(node):
            nonlocal work
            length = int(node.length)
            if not node.children:
                return [{length*k: factor(node,k)} if length*k <= target else {}
                        for k in range(min(m,node.count)+1)]
            out = [{0:1.0}]; left_size = 0
            for child in node.children:
                rhs = visit(child)
                new = [defaultdict(float) for _ in range(min(m+1,len(out)+len(rhs)-1))]
                for i,a in enumerate(out):
                    for j,b in enumerate(rhs[:m+1-i]):
                        prob = float(Fraction(choose(left_size,i)*choose(child.size,j),
                                              choose(left_size+child.size,i+j)))
                        for u,x in a.items():
                            for v,y in b.items():
                                if u+v <= target:
                                    new[i+j][u+v] += prob*x*y
                                    work += 1
                out = new; left_size += child.size
            return [{z+length*k: w*factor(node,k) for z,w in row.items()
                     if z+length*k <= target} for k,row in enumerate(out)]
        return visit(it)[m].get(target,0.0)
    return sum(conditioned(a) for a in range(1,bound+1)), work


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('tree', help='JSON tree file')
    ap.add_argument('m', type=int)
    ap.add_argument('--nonclock', action='store_true', help='both orders with sample-specific mean depth')
    args = ap.parse_args()
    tree = read_tree(json.load(open(args.tree)))
    if args.nonclock:
        q2 = general_inverse_simpson_moments(tree,args.m)
        a,work = general_shannon_moment(tree,args.m,1)
        b,_ = general_shannon_moment(tree,args.m,2)
        result = {'q1': {'mean_float':a,'variance_float':b-a*a,'pair_products_per_moment':work},
                  'q2':{k: str(v) if isinstance(v,Fraction) else v for k,v in q2.items()}}
    else:
        result = run(tree,args.m)
    print(json.dumps(result, indent=2))
