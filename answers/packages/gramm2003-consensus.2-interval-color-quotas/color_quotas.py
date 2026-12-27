"""Compressed coloring with interval quotas. Run with an instance JSON on stdin.

A template has a multiplicity "colors", a permutation "order", half-open
interval quotas [start,stop,lo,hi] in this order, and optionally "supports"
listing allowed nonempty supports. Indices start at zero.
"""
from itertools import accumulate
import json
import sys


def natural(value):
    return type(value) is int and value >= 0


def normalize(data):
    sizes = data['sizes']
    if not isinstance(sizes,list) or not sizes or not all(natural(x) and x>0 for x in sizes):
        raise ValueError('sizes must be positive integers')
    d = len(sizes)
    def types(xs):
        if not isinstance(xs,list) or not all(natural(i) and i<d for i in xs) or len(set(xs))!=len(xs):
            raise ValueError('invalid or repeated type')
        return tuple(xs)
    clique = set(types(data.get('cliques',[])))
    adjacent = set()
    for edge in data.get('edges',[]):
        a,b = types(edge)
        adjacent.add(tuple(sorted((a,b))))
    templates = []
    for t in data['templates']:
        order = types(t.get('order',list(range(d))))
        if len(order)!=d or not natural(t['colors']):
            raise ValueError('invalid permutation or multiplicity')
        quotas = []
        for a,b,lo,hi in t.get('quotas',[]):
            if not all(map(natural,(a,b,lo,hi))) or not a<b<=d or lo>hi:
                raise ValueError('invalid quota')
            quotas.append((a,b,lo,hi))
        if 'supports' in t:
            choices = {tuple(sorted(types(c))) for c in t['supports']}
        else:
            choices = {tuple(i for i in range(d) if mask>>i&1) for mask in range(1,2**d)}
        allowed = [support for support in sorted(choices) if support and
                   not any(a in support and b in support for a,b in adjacent)]
        templates.append((t['colors'],order,quotas,allowed))
    return sizes,clique,adjacent,templates


def distribute(total, order, colors):
    """Run-length encoding of rows, each as [multiplicity, type vector]."""
    if colors == 0:
        if any(total): raise ValueError('nonempty aggregate at zero multiplicity')
        return []
    prefix = [0]+list(accumulate(total[i] for i in order))
    cuts = sorted({0,colors} | {z%colors for z in prefix})
    runs = []
    for a,b in zip(cuts,cuts[1:]):
        row = [0]*len(total)
        for j,i in enumerate(order):
            row[i] = (prefix[j+1]+colors-1-a)//colors - (prefix[j]+colors-1-a)//colors
        runs.append([b-a,row])
    return runs


def solve(data):
    """Z3 is a practical exact backend for the integer model; see paper for FPT."""
    import z3
    sizes,clique,edges,templates = normalize(data)
    model = z3.Solver()
    by_type = [[] for _ in sizes]
    blocks = []
    for j,(multiplicity,order,quotas,allowed) in enumerate(templates):
        counts = []
        for k,support in enumerate(allowed):
            x = z3.Int(f'x_{j}_{k}')
            model.add(x>=0)
            counts.append(x)
            totals = {}
            for i in support:
                y = z3.Int(f'y_{j}_{k}_{i}')
                totals[i] = y
                model.add(y>=x, y<=x*(1 if i in clique else sizes[i]))
                by_type[i].append(y)
            for a,b,lo,hi in quotas:
                q = sum(totals.get(i,0) for i in order[a:b])
                model.add(lo*x<=q,q<=hi*x)
            blocks.append((j,order,support,x,totals))
        model.add(sum(counts)==multiplicity)
    for i,terms in enumerate(by_type):
        model.add(sum(terms)==sizes[i])
    status = model.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise RuntimeError(f'solver returned {status}')
    solution = model.model()
    value = lambda v:solution.eval(v,model_completion=True).as_long()
    result = []
    for j,order,support,x,totals in blocks:
        m = value(x)
        if m:
            ys = [value(totals[i]) if i in totals else 0 for i in range(len(sizes))]
            result.append(dict(template=j,support=list(support),runs=distribute(ys,order,m)))
    return result


def validate(data, certificate):
    """Verify a compressed output from row patterns, independently of a solver."""
    sizes,clique,edges,templates = normalize(data)
    used = [0]*len(templates)
    consumed = [0]*len(sizes)
    for block in certificate:
        j = block['template']
        if not natural(j) or j>=len(templates): return False
        _,order,quotas,allowed = templates[j]
        support = tuple(block['support'])
        if support not in allowed: return False
        for m,row in block['runs']:
            if not natural(m) or m<1 or len(row)!=len(sizes) or not all(map(natural,row)): return False
            if tuple(i for i,n in enumerate(row) if n)!=support: return False
            if any(row[i]>1 for i in clique): return False
            if any(not lo<=sum(row[i] for i in order[a:b])<=hi for a,b,lo,hi in quotas): return False
            used[j]+=m
            for i,n in enumerate(row): consumed[i]+=m*n
    return consumed==sizes and used==[m for m,_,_,_ in templates]


if __name__=='__main__':
    data=json.load(sys.stdin)
    cert=solve(data)
    if cert is not None and not validate(data,cert):
        raise RuntimeError('invalid solver certificate')
    print(json.dumps(dict(feasible=cert is not None, blocks=cert)))
