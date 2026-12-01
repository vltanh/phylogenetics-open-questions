"""Independent graph-level audit of the gall-address semantics and forcing gadget.

Enumerates the standard reduced binary level-1 root decomposition, constructs
actual directed graphs, enumerates reticulation switchings, and reads displayed
triplets from LCAs. This route does not use the formal display predicate.
Finite checks corroborate the proofs; they do not establish arbitrary-size claims.
"""
from collections import deque
from functools import cache
from itertools import combinations, product, permutations
from pathlib import Path
import json


@cache
def parts(U):
 U=tuple(U)
 if not U:return ((),)
 a=U[0]; out=[]
 for p in parts(U[1:]):
  out.append(((a,),)+p)
  for i in range(len(p)):
   out.append(tuple(sorted(p[:i]+(tuple(sorted((a,)+p[i])),)+p[i+1:])))
 return tuple(out)


@cache
def networks(U):
 U=tuple(U)
 if len(U)==1:return (('L',U[0]),)
 out=set(); u=set(U)
 for k in range(1,len(U)):
  for A in combinations(U,k):
   B=tuple(sorted(u-set(A)))
   if min(U) in A:
    for x,y in product(networks(A),networks(B)):
     out.add(('T',x,y))
   for P in parts(A):
    for chosen in product(*(networks(C) for C in P)):
     for order in permutations(chosen):
      for i in range(len(order)+1):
       sides=sorted((order[:i],order[i:]))
       for bottom in networks(B):
        out.add(('R',sides[0],sides[1],bottom))
 return tuple(sorted(out))


def expand(term):
    arcs, leaves = {}, {}

    def vertex():
        v = len(arcs)
        arcs[v] = set()
        return v

    def build(t):
        if t[0] == 'L':
            v = vertex()
            leaves[t[1]] = v
            return v
        r = vertex()
        if t[0] == 'T':
            arcs[r].update((build(t[1]), build(t[2])))
            return r
        h = vertex()
        for side in (t[1], t[2]):
            p = r
            for child in side:
                q = vertex()
                arcs[p].add(q)
                arcs[q].add(build(child))
                p = q
            arcs[p].add(h)
        arcs[h].add(build(t[3]))
        return r

    root = build(term)
    return root, arcs, leaves


def topology(arcs):
    parents = {v: set() for v in arcs}
    for a, children in arcs.items():
        for b in children:
            parents[b].add(a)
    deg = {v: len(p) for v, p in parents.items()}
    todo = deque(v for v in arcs if not deg[v])
    order = []
    while todo:
        v = todo.popleft()
        order.append(v)
        for w in arcs[v]:
            deg[w] -= 1
            if deg[w] == 0:
                todo.append(w)
    assert len(order) == len(arcs), 'not a DAG'
    return parents, order


def triple(a, b, c):
    return (min(a, b), max(a, b), c)


def displayed(arcs, leaves):
    parents, order = topology(arcs)
    root = order[0]
    retics = [v for v in order if len(parents[v]) > 1]
    answers = set()
    for selected in product(*(parents[v] for v in retics)):
        chosen = dict(zip(retics, selected))
        anc, depth = {root: {root}}, {root: 0}
        for v in order[1:]:
            p = chosen[v] if v in chosen else next(iter(parents[v]))
            anc[v] = anc[p] | {v}
            depth[v] = depth[p] + 1
        def lca(a,b):
            return max(anc[leaves[a]] & anc[leaves[b]], key=depth.get)
        for a,b,c in combinations(sorted(leaves), 3):
            pairs = [(depth[lca(a,b)],triple(a,b,c)),
                     (depth[lca(a,c)],triple(a,c,b)),
                     (depth[lca(b,c)],triple(b,c,a))]
            pairs.sort(reverse=True)
            assert pairs[0][0] > pairs[1][0]
            answers.add(pairs[0][1])
    return answers



def addresses(term):
    """Encode graph root blocks by finite gall-port addresses."""
    if term[0] == 'L':
        return {term[1]: ()}
    out = {}
    if term[0] == 'T':
        children = [((False, 0), term[1]), ((True, 0), term[2])]
    else:
        children = [((side, i), child) for side in (False, True)
                    for i, child in enumerate(term[1 + int(side)])]
        children.append((None, term[3]))
    for port, child in children:
        for leaf, tail in addresses(child).items():
            out[leaf] = (port,) + tail
    return out


def port_triplet(p, q, r):
    if p == q:
        return p != r
    if p == r or q == r:
        return False
    if p is None:
        return q[0] != r[0] or r[1] < q[1]
    if q is None:
        return p[0] != r[0] or r[1] < p[1]
    if r is None:
        return p[0] == q[0]
    return p[0] == q[0] and (r[0] != p[0] or (r[1] < p[1] and r[1] < q[1]))


def code_displays(code, a, b, c):
    for p, q, r in zip(code[a], code[b], code[c]):
        if not p == q == r:
            return port_triplet(p, q, r)
    return False


ANCHORS = {triple(0,1,3), triple(0,3,2), triple(1,3,0), triple(2,3,1)}
GUARDS = {triple(4,1,0), triple(1,3,4)}


def verify():
    rows = []
    for n in range(1, 6):
        terms = networks(tuple(range(n)))
        witnesses = 0
        restrictions = 0
        for term in terms:
            _, arcs, leaves = expand(term)
            actual = displayed(arcs, leaves)
            code = addresses(term)
            expected = set()
            for a, b, c in combinations(range(n), 3):
                restrictions += 1
                for x, y, z in ((a,b,c),(a,c,b),(b,c,a)):
                    if code_displays(code,x,y,z):
                        expected.add(triple(x,y,z))
            assert actual == expected, (term, actual, expected)
            if n == 4 and ANCHORS <= actual:
                witnesses += 1
            if n == 5 and ANCHORS | GUARDS <= actual:
                witnesses += 1
        if n in (4,5):
            assert witnesses == 1, (n, witnesses)
        rows.append({'taxa': n, 'networks': len(terms),
                     'triple_restrictions': restrictions,
                     'gadget_witnesses': witnesses if n in (4,5) else None})
        print(rows[-1], flush=True)
    return {'graph_semantics': rows, 'lean_compiled': False,
            'status': 'all graph-switching and address semantics checks passed'}


if __name__ == '__main__':
    result = verify()
    Path(__file__).with_name('dag_audit.json').write_text(json.dumps(result, indent=2)+'\n')
