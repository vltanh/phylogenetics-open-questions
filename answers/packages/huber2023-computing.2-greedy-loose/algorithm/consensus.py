"""Greedy, loose and deletion-bounded consensus for observed compressed 1-nested inputs."""
import argparse
import json
from collections import Counter
from itertools import combinations
from compatibility import compatible, pair, pair_ok, forbidden
from reconstruct import reconstruct


def mandatory(taxa):
    return frozenset([pair(taxa),*(pair([x]) for x in taxa)])


def closure(features):
    return frozenset(features) | {pair(h) for s,h in features if h}


def local_ok(features):
    return all(pair_ok(a,b) for a,b in combinations(features,2)) and not any(
        forbidden(a,b,c) or forbidden(a,c,b) or forbidden(b,c,a)
        for a,b,c in combinations(features,3))


def encode_graph(data):
    """Compute the strict and non-strict descendant sets from a promised source network."""
    root=data['root']
    leaves=dict(zip(data['leaf_vertices'],range(len(data['leaf_vertices']))))
    adj={}
    for a,b in data['edges']:
        adj.setdefault(a,[]).append(b)
    def descendants(start,blocked=None):
        pending=[start]
        visited=set()
        while pending:
            v=pending.pop()
            if v==blocked or v in visited:
                continue
            visited.add(v)
            pending.extend(adj.get(v,()))
        return visited
    system=set()
    for v in descendants(root):
        below=descendants(v)&leaves.keys()
        bypass=descendants(root,v)&below
        system.add(pair([leaves[w] for w in below-bypass],[leaves[w] for w in bypass]))
    return system


class Consensus:
    def __init__(self,taxa,profile):
        self.taxa=tuple(taxa)
        if not self.taxa or not profile or len(set(taxa))!=len(taxa):
            raise ValueError('Require a nonempty taxon set and profile')
        self.base=mandatory(taxa)
        self.support=Counter()
        for row in profile:
            if not compatible(taxa,row):
                raise ValueError('Incompatible input encoding')
            self.support.update(row)
        self.seed=frozenset(p for p,w in self.support.items()
                            if (3*w>2*len(profile) if p[1] else 2*w>len(profile)))
        candidates=set(self.support)-self.base
        self.edges=set()
        inc={q:[] for q in candidates}
        for size in (2,3):
            for subset in combinations(candidates,size):
                if size==3 and any(frozenset(s) in self.edges for s in combinations(subset,2)):
                    continue
                if local_ok(closure(subset)):
                    continue
                e=frozenset(subset)
                self.edges.add(e)
                for q in e:
                    inc[q].append(e)
        self.inc=inc

    def greedy(self,seed=True,order=None):
        # Input taxon order gives a deterministic tie-break unless an order is supplied.
        def key(q):
            return (-self.support[q],tuple(x in q[0] for x in self.taxa),
                    tuple(x in q[1] for x in self.taxa))
        chosen=set(self.seed if seed else self.base)
        order=sorted(self.inc,key=key) if order is None else list(order)
        if set(order)!=set(self.inc) or len(order)!=len(self.inc):
            raise ValueError('Priority order must list each nonmandatory feature once')
        for q in order:
            if q not in chosen and all(not (edge-{q})<=chosen for edge in self.inc[q]):
                chosen.update(closure({q}))
        return frozenset(chosen)

    def loose(self):
        return self.base|{q for q,edges in self.inc.items() if not edges}

    def within_loss(self,budget):
        """Return a valid system of omitted support at most budget, or None."""
        if budget<0:
            return None
        def visit(deleted,left):
            edge=next((e for e in self.edges if e.isdisjoint(deleted)),None)
            if edge is None:
                return closure(self.support.keys()-deleted)
            for q in edge:
                if self.support[q]<=left:
                    result=visit(deleted|{q},left-self.support[q])
                    if result is not None:
                        return result
            return None
        return visit(set(),budget)

    def network(self,features):
        def bits(part):
            return ''.join('1' if x in part else '0' for x in self.taxa)
        net=reconstruct(sorted((bits(s),bits(h)) for s,h in features))
        return dict(root=net.root,edges=net.edges,leaf_vertices=net.leaf_vertices)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',help='JSON object with n and networks')
    parser.add_argument('--loss',type=int,help='integer support-loss budget')
    args=parser.parse_args()
    with open(args.file) as stream:
        data=json.load(stream)
    profile=[encode_graph(row) if 'edges' in row else {pair(s,h) for s,h in row['pairs']}
             for row in data['networks']]
    con=Consensus(range(data['n']),profile)
    output={'greedy':con.network(con.greedy()),'loose':con.network(con.loose())}
    if args.loss is not None:
        result=con.within_loss(args.loss)
        output['within_loss']=None if result is None else con.network(result)
    print(json.dumps(output))
