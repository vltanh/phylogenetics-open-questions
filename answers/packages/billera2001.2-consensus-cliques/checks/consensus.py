"""Exact BHV Fréchet consensus on a P3-free observed-split incompatibility graph.

Rooted clades C subset of all taxa, with 2 <= |C| < n. The rooted BHV
metric is the ordinary BHV metric (equivalently unrooted with a fixed
outgroup). Input branch lengths and sample weights are nonnegative rationals.
The result is exact only when the observed incompatibility graph is a union
of cliques; rejection is NOT a claim that a general BHV mean is intractable.
"""
from fractions import Fraction as Q
from itertools import combinations
import json, sys


def compatible(a,b):
    return a <= b or b <= a or a.isdisjoint(b)


def parse(data):
    taxa=frozenset(data['taxa'])
    if len(taxa)<3 or len(taxa)!=len(data['taxa']):
        raise ValueError('at least three distinct taxa')
    trees=[]
    for entry in data['trees']:
        w=Q(entry.get('weight','1'))
        if w<0: raise ValueError('nonnegative sample weights required')
        d={}
        for edge in entry['splits']:
            c=frozenset(edge['clade']);v=Q(edge['length'])
            if not c <= taxa or not 2<=len(c)<len(taxa):
                raise ValueError('invalid rooted clade')
            if v<0 or c in d: raise ValueError('negative or duplicated edge')
            if v: d[c]=v
        if any(not compatible(x,y) for x,y in combinations(d,2)):
            raise ValueError('an input tree has incompatible clades')
        trees.append((w,d))
    if not trees or sum((w for w,_ in trees),Q(0))<=0:
        raise ValueError('positive total weight required')
    return taxa,trees


def graph_components(items,adj):
    unused=set(range(len(items)));components=[]
    while unused:
        root=min(unused); stack=[root];unused.remove(root); comp=[]
        while stack:
            i=stack.pop();comp.append(i)
            for j in sorted(adj[i] & unused):
                unused.remove(j);stack.append(j)
        components.append(sorted(comp))
    return components


def induced_p3(component,adj):
    """Return vertices a,b,c with a~b~c but a not~c; otherwise None."""
    for a in component:
        for b in sorted(adj[a].intersection(component)):
            for c in sorted(adj[b].intersection(component)):
                if c!=a and c not in adj[a]: return (a,b,c)
    return None


def recognize(trees):
    items=sorted(set().union(*(set(d) for _,d in trees)),key=lambda c:(len(c),tuple(sorted(c))))
    adj=[set() for _ in items]
    for i,j in combinations(range(len(items)),2):
        if not compatible(items[i],items[j]):
            adj[i].add(j);adj[j].add(i)
    components=graph_components(items,adj)
    for comp in components:
        if sum(len(adj[i] & set(comp)) for i in comp)!=len(comp)*(len(comp)-1):
            witness=induced_p3(comp,adj)
            assert witness is not None
            return {'supported':False,'p3':[items[i] for i in witness],
                    'n_splits':len(items),'components':components}
    return {'supported':True,'items':items,'components':components,'adj':adj}


def solve(data):
    taxa,trees=parse(data)
    test=recognize(trees)
    if not test['supported']:
        return {'status':'outside P3-free class',
                'induced_P3':[sorted(c) for c in test['p3']],
                'meaning':'first and second conflict; second and third conflict; first and third compatible'}
    W=sum((w for w,_ in trees),Q(0))
    accum={s:sum((w*d.get(s,Q(0)) for w,d in trees),Q(0)) for s in test['items']}
    output=[]; details=[]
    for comp in test['components']:
        clades=[test['items'][i] for i in comp]
        total=sum((accum[s] for s in clades),Q(0))
        peaks=sorted(clades,key=lambda s:(-accum[s],tuple(sorted(s))))
        winner=peaks[0];gap=2*accum[winner]-total
        if gap>0:
            output.append({'clade':sorted(winner),'length':str(gap/W)})
        details.append({'alternatives':[sorted(s) for s in clades],
                        'weighted_length_sums':[str(accum[s]) for s in clades],
                        'winning_margin':str(gap), 'selected':sorted(winner) if gap>0 else None})
    return {'status':'exact', 'taxa':sorted(taxa), 'total_weight':str(W),
            'mean_splits':sorted(output,key=lambda d:(len(d['clade']),d['clade'])),
            'components':details,
            'certificate':'Each incompatibility component is a clique; BHV sample-support subspace is a product of metric spiders.'}


def main():
    data=json.load(sys.stdin)
    print(json.dumps(solve(data),indent=2))

if __name__=='__main__':main()
