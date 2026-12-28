"""Local consensus of compressed rooted 1-nested networks with named leaves."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
import argparse
import json


@dataclass
class Net:
    root:int
    edges:set
    leaves:dict  # taxon -> vertex

    def vertices(self):
        return {self.root,*self.leaves.values(),*(v for e in self.edges for v in e)}

    def maps(self):
        parents=defaultdict(set)
        children=defaultdict(set)
        for u,v in self.edges:
            parents[v].add(u)
            children[u].add(v)
        return parents,children

    def topological(self):
        parents,children=self.maps()
        pending=[v for v in self.vertices() if not parents[v]]
        output=[]
        while pending:
            v=pending.pop()
            output.append(v)
            for w in children[v]:
                parents[w].remove(v)
                if not parents[w]:
                    pending.append(w)
        if len(output)!=len(self.vertices()):
            raise ValueError('cyclic input')
        return output

    def expand(self):
        parents,children=self.maps()
        edges=set(self.edges)
        leaves=dict(self.leaves)
        next_id=max(self.vertices())+1
        for v in self.vertices():
            if len(parents[v])==2:
                w=next_id
                next_id+=1
                for c in children[v]:
                    edges.remove((v,c))
                    edges.add((w,c))
                edges.add((v,w))
                for taxon,leaf in list(leaves.items()):
                    if v==leaf:
                        leaves[taxon]=w
        return Net(self.root,edges,leaves)

    def compress(self):
        parents,children=self.maps()
        rename={v:v for v in self.vertices()}
        for v in self.vertices():
            if len(parents[v])==2:
                w,=children[v]
                if len(parents[w])!=1:
                    raise ValueError('unexpandable reticulation')
                rename[w]=v
        return Net(self.root,{(rename[u],rename[v]) for u,v in self.edges if rename[u]!=rename[v]},
                   {t:rename[v] for t,v in self.leaves.items()})

    def information(self):
        parents,children=self.maps()
        order=self.topological()
        dom={}
        for v in order:
            common=set.intersection(*(dom[p] for p in parents[v])) if parents[v] else set()
            dom[v]=common|{v}
        label={v:t for t,v in self.leaves.items()}
        desc={}
        for v in reversed(order):
            desc[v]={label[v]} if v in label else set().union(*(desc[c] for c in children[v]))
        return order,dom,desc

    def signature(self):
        compressed=self.compress()
        order,dom,desc=compressed.information()
        return frozenset((frozenset(t for t in desc[v] if v in dom[compressed.leaves[t]]),
                          frozenset(t for t in desc[v] if v not in dom[compressed.leaves[t]]))
                         for v in order)

    def restrict(self,taxa):
        taxa=frozenset(taxa)
        if len(taxa)==1:
            return Net(0,set(),{next(iter(taxa)):0})
        order,dom,desc=self.information()
        common=set.intersection(*(dom[self.leaves[t]] for t in taxa))
        anchor=next(v for v in reversed(order) if v in common)
        start=order.index(anchor)
        # Ancestors of selected leaves after their common stable ancestor
        # all lie downstream of that ancestor on a selected root-to-leaf path.
        keep={v for v in order[start:] if desc[v]&taxa}
        edges={(u,v) for u,v in self.edges if u in keep and v in keep}
        labels={t:self.leaves[t] for t in taxa}
        current=Net(anchor,edges,labels)
        while True:
            parents,children=current.maps()
            unary=next((v for v in current.vertices() if len(parents[v])==len(children[v])==1),None)
            if unary is None:
                if len(children[current.root])==1:
                    nxt,=children[current.root]
                    current.edges.remove((current.root,nxt))
                    current.root=nxt
                    continue
                return current
            p,=parents[unary]
            q,=children[unary]
            edges.remove((p,unary))
            edges.remove((unary,q))
            edges.add((p,q))

    def groups(self):
        _,children=self.maps()
        _,_,desc=self.information()
        groups=[desc[c] for c in children[self.root]]
        if any(a&b for a,b in combinations(groups,2)):
            return [set(self.leaves)]
        return groups

    def is_star(self):
        return len(self.leaves)<=1 or self.edges=={(self.root,v) for v in self.leaves.values()}

    def data(self):
        return {'root':self.root,'edges':sorted(self.edges),
                'leaf_vertices':[self.leaves[t] for t in sorted(self.leaves)]}


def graft(parts):
    edges=set()
    leaves={}
    nxt=1
    for net in parts:
        ids={v:i for i,v in enumerate(net.vertices(),nxt)}
        nxt+=len(ids)
        edges.add((0,ids[net.root]))
        edges.update((ids[u],ids[v]) for u,v in net.edges)
        leaves.update({t:ids[v] for t,v in net.leaves.items()})
    return Net(0,edges,leaves)


def local(profile):
    """The first minimizing input breaks medoid ties at indecomposable blocks."""
    if not profile:
        raise ValueError('empty network profile')
    X=frozenset(profile[0].leaves)
    if not X or any(frozenset(net.leaves)!=X for net in profile):
        raise ValueError('require the same nonempty leaf set')
    tables=[]
    restrictions=[]
    for net in profile:
        rows={frozenset(y):net.restrict(y) for y in combinations(X,3)}
        restrictions.append(rows)
        tables.append({y:trinet.signature() for y,trinet in rows.items()})
    locks={y:t for y,t in restrictions[0].items() if not t.is_star() and
           all(row[y]==tables[0][y] for row in tables[1:])}

    def build(block):
        inputs=[net.restrict(block) for net in profile]
        if len(block)<3:
            sig=[net.signature() for net in inputs]
        else:
            keys=[y for y in tables[0] if y<=block]
            sig=[tuple(row[y] for y in keys) for row in tables]
        if all(a==sig[0] for a in sig):
            return inputs[0]
        parent={t:t for t in block}
        def root(t):
            while t!=parent[t]:
                parent[t]=parent[parent[t]]
                t=parent[t]
            return t
        for y,lock in locks.items():
            subset=y&block
            if len(subset)<2:
                continue
            for group in lock.restrict(subset).groups():
                first=next(iter(group))
                for t in group:
                    parent[root(t)]=root(first)
        groups=defaultdict(set)
        for t in block:
            groups[root(t)].add(t)
        if len(groups)>1:
            return graft([build(frozenset(g)) for g in groups.values()])
        if len(block)<3:
            medoid=min(range(len(inputs)),key=lambda i:sum(sig[i]!=s for s in sig))
        else:
            medoid=min(range(len(inputs)),key=lambda i:sum(
                sum(a!=b for a,b in zip(sig[i],s)) for s in sig))
        return inputs[medoid]
    return build(X)


def parse(data):
    return Net(data['root'],set(map(tuple,data['edges'])),
               dict(enumerate(data['leaf_vertices']))).expand()


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',help='JSON list of compressed networks with root, edges, and leaf_vertices')
    args=p.parse_args()
    with open(args.file) as stream:
        print(json.dumps(local(list(map(parse,json.load(stream)))).compress().data()))
