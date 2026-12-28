"""Shared-root conflict solver for Wawerka et al.'s displayed-tree DC score.

The DC convention is sum_{gene arcs}(species-path length - 1), exactly
Equation (1) of doi:10.1186/s13015-022-00218-8. It may be negative for
multilabelled gene trees. All arithmetic is exact; no heuristic pruning.
"""
from __future__ import annotations
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json
import math
import sys

INF = math.inf


class Network:
    def __init__(self, edges, labels):
        self.edges = tuple(sorted(tuple(e) for e in edges))
        self.labels = dict(labels)
        self.nodes = sorted(set(self.labels) | {x for e in self.edges for x in e})
        self.ch = {v: [] for v in self.nodes}
        self.pa = {v: [] for v in self.nodes}
        for a, b in self.edges:
            self.ch[a].append(b)
            self.pa[b].append(a)
        roots = [v for v in self.nodes if not self.pa[v]]
        if len(roots) != 1:
            raise ValueError("network must have one root")
        self.root = roots[0]
        if len(self.edges) != len(set(self.edges)):
            raise ValueError("parallel input arcs are not supported")
        self.retics = {v for v in self.nodes if len(self.pa[v]) == 2}
        indeg = {v: len(self.pa[v]) for v in self.nodes}
        q = deque(roots)
        self.topo = []
        while q:
            v = q.popleft()
            self.topo.append(v)
            for c in self.ch[v]:
                indeg[c] -= 1
                if not indeg[c]:
                    q.append(c)
        if len(self.topo) != len(self.nodes):
            raise ValueError("network is not acyclic")
        for v in self.nodes:
            deg = (len(self.pa[v]), len(self.ch[v]))
            if not self.ch[v]:
                if v not in self.labels or deg != (1, 0):
                    raise ValueError("leaves need labels and one parent")
            elif v in self.labels:
                raise ValueError("only leaves may be labelled")
            elif v == self.root:
                if deg != (0, 2):
                    raise ValueError("root must have two children")
            elif deg not in {(1, 2), (2, 1)}:
                raise ValueError("network must be binary")
            if self.ch[v] and all(c in self.retics for c in self.ch[v]):
                raise ValueError("network must be tree-child")
        if len(set(self.labels.values())) != len(self.labels):
            raise ValueError("species labels must be distinct")

    def delete(self, edge):
        """Delete one incoming reticulation arc and suppress unary vertices."""
        edge = tuple(edge)
        if edge not in self.edges or edge[1] not in self.retics:
            raise ValueError("deletion must choose a reticulation arc")
        es = set(self.edges)
        es.remove(edge)
        vertices = set(self.nodes)
        while True:
            changed = False
            for v in sorted(vertices):
                incoming = [(a, b) for a, b in es if b == v]
                outgoing = [(a, b) for a, b in es if a == v]
                if v not in self.labels and len(outgoing) == 1 and len(incoming) <= 1:
                    es.difference_update(incoming + outgoing)
                    if incoming:
                        es.add((incoming[0][0], outgoing[0][1]))
                    vertices.remove(v)
                    changed = True
                    break
            if not changed:
                break
        return Network(es, self.labels)

    def complete(self, demands):
        """Complete a regular demand set to a displayed species tree."""
        chosen = {}
        for a, r in demands:
            if r in chosen and chosen[r] != a:
                raise ValueError("conflicting demands")
            chosen[r] = a
        es = set(self.edges)
        for r in self.retics:
            parent = chosen.get(r, self.pa[r][0])
            es.difference_update((p, r) for p in self.pa[r] if p != parent)
        vertices = set(self.nodes)
        while True:
            found = False
            for v in sorted(vertices):
                inc = [(a, b) for a, b in es if b == v]
                out = [(a, b) for a, b in es if a == v]
                if v not in self.labels and len(out) == 1 and len(inc) <= 1:
                    es.difference_update(inc + out)
                    if inc:
                        es.add((inc[0][0], out[0][1]))
                    vertices.remove(v)
                    found = True
                    break
            if not found:
                break
        return Network(es, self.labels)

    def serial(self):
        return {"edges": [list(e) for e in self.edges], "labels": self.labels}


class Gene:
    def __init__(self, edges, labels, allowed=None):
        self.edges = tuple(sorted(tuple(sorted(e)) for e in edges))
        self.labels = dict(labels)
        self.nodes = sorted(set(self.labels) | {x for e in self.edges for x in e})
        self.adj = {v: [] for v in self.nodes}
        for a, b in self.edges:
            self.adj[a].append(b)
            self.adj[b].append(a)
        if len(self.edges) != len(self.nodes)-1 or len(self.edges) != len(set(self.edges)):
            raise ValueError("gene graph must be a simple tree")
        reached = {self.nodes[0]}
        todo = [self.nodes[0]]
        while todo:
            v = todo.pop()
            for w in self.adj[v]:
                if w not in reached:
                    reached.add(w)
                    todo.append(w)
        if len(reached) != len(self.nodes):
            raise ValueError("gene graph is disconnected")
        for v in self.nodes:
            if len(self.adj[v]) == 1:
                if v not in self.labels:
                    raise ValueError("gene leaves need species labels")
            elif len(self.adj[v]) != 3 or v in self.labels:
                raise ValueError("gene tree must have degree-three internal nodes")
        self.allowed = self.edges if allowed is None else tuple(sorted({tuple(sorted(e)) for e in allowed}))
        if not self.allowed or not set(self.allowed) <= set(self.edges):
            raise ValueError("allowed roots must be a nonempty set of gene edges")


@dataclass
class Row:
    d: dict
    u: dict
    f: dict
    up: dict
    fp: dict


class AllRootDP:
    """One row per oriented cut component; no repeated rooted-tree traversal."""
    def __init__(self, gene, network):
        self.g, self.n = gene, network
        if not set(gene.labels.values()) <= set(network.labels.values()):
            raise ValueError("every gene label must occur in the species network")
        self.rows = {}
        self.dependencies = {}
        self.cells = 0
        queue = deque((v, gene.adj[v][0]) for v in gene.labels)
        queued = set(queue)
        while queue:
            key = queue.popleft()
            v, parent = key
            children = [(c, v) for c in gene.adj[v] if c != parent]
            if not all(c in self.rows for c in children):
                raise AssertionError("message dependency not ready")
            self.dependencies[key] = tuple(children)
            self.rows[key] = self.make_row(children, gene.labels.get(v))
            for q in gene.adj[parent]:
                out = (parent, q)
                if out not in queued and all((c, parent) in self.rows for c in gene.adj[parent] if c != q):
                    queue.append(out)
                    queued.add(out)
        if len(self.rows) != 2*len(gene.edges):
            raise AssertionError("directed-edge schedule was incomplete")
        self.root_values = {}
        self.root_states = {}
        for a, b in gene.allowed:
            values = [(self.rows[a,b].f[s] + self.rows[b,a].f[s], s)
                      for s in network.nodes if s not in network.retics]
            value, state = min(values)
            self.root_values[a,b] = value - (len(gene.edges)+1)
            self.root_states[a,b] = state
        self.best_edge = min(gene.allowed, key=lambda e: (self.root_values[e], e))
        self.value = self.root_values[self.best_edge]

    def make_row(self, children, label):
        n = self.n
        d, u, f, up, fp = {}, {}, {}, {}, {}
        for s in reversed(n.topo):
            self.cells += 1
            if label is not None:
                d[s] = 0 if n.labels.get(s) == label else INF
            elif s in n.retics:
                d[s] = INF
            else:
                d[s] = sum(self.rows[c].f[s] for c in children)
            if not n.ch[s]:
                u[s], f[s] = d[s], d[s]
                up[s], fp[s] = ("d",), ("d",)
            elif s in n.retics:
                c = n.ch[s][0]
                u[s] = 1+u[c]
                up[s] = ("r", c)
                f[s], fp[s] = INF, ("d",)
            else:
                a, b = n.ch[s]
                tau = lambda v: 0 if v in n.retics else 1
                weight = tau(a)*tau(b)
                options = [(d[s], ("d",)), (weight+u[a], ("c",a,b)), (weight+u[b], ("c",b,a))]
                u[s], up[s] = min(options, key=lambda z: z[0])
                options = [(d[s], ("d",)), (tau(a)+u[a], ("c",a)), (tau(b)+u[b], ("c",b))]
                f[s], fp[s] = min(options, key=lambda z: z[0])
        return Row(d,u,f,up,fp)

    def demands(self, edge=None):
        """Trace one minimizing root only; union sets once after traversal.

        This deliberately does NOT store O(r)-size sets in every DP cell.
        There are O(|G||N|) visited trace states for this one gene rooting.
        """
        edge = self.best_edge if edge is None else tuple(sorted(edge))
        a,b = edge
        s = self.root_states[edge]
        todo = [("f",(a,b),s),("f",(b,a),s)]
        result = set()
        while todo:
            mode,key,s = todo.pop()
            row = self.rows[key]
            if mode == "d":
                todo.extend(("f",c,s) for c in self.dependencies[key])
                continue
            choice = row.fp[s] if mode == "f" else row.up[s]
            if choice[0] == "d":
                todo.append(("d",key,s))
            elif choice[0] == "r":
                todo.append(("u",key,choice[1]))
            else:
                c = choice[1]
                if c in self.n.retics:
                    result.add((s,c))
                if mode == "u":
                    sibling = choice[2]
                    if sibling in self.n.retics:
                        other = next(p for p in self.n.pa[sibling] if p != s)
                        result.add((other,sibling))
                todo.append(("u",key,c))
        return result


def tree_dc(gene, species, root_edge):
    """Independent rooted LCA evaluator; species has no reticulations."""
    if species.retics:
        raise ValueError("LCA evaluator expects a species tree")
    depth={species.root:0}
    for v in species.topo:
        for c in species.ch[v]:
            depth[c]=depth[v]+1
    leaf={label:v for v,label in species.labels.items()}
    def lca(a,b):
        while a!=b:
            if depth[a]>=depth[b]:a=species.pa[a][0]
            else:b=species.pa[b][0]
        return a
    def rec(v,p):
        kids=[c for c in gene.adj[v] if c!=p]
        if not kids:return leaf[gene.labels[v]],0
        x,cx=rec(kids[0],v);y,cy=rec(kids[1],v)
        z=lca(x,y)
        return z,cx+cy+depth[x]+depth[y]-2*depth[z]-2
    a,b=root_edge
    x,cx=rec(a,b);y,cy=rec(b,a);z=lca(x,y)
    return cx+cy+depth[x]+depth[y]-2*depth[z]-2


def solve(network, genes, weights=None):
    """One shared displayed tree, individually rooted gene trees, exact score."""
    weights=[Fraction(1)]*len(genes) if weights is None else [Fraction(w) for w in weights]
    if len(weights)!=len(genes) or not genes or any(w<0 for w in weights):
        raise ValueError("nonempty gene list and nonnegative weights are required")
    stats={"dp_calls":0,"search_nodes":0,"row_cells":0,"regular_stops":0}
    def search(n):
        stats["search_nodes"]+=1
        dps=[AllRootDP(g,n) for g in genes]
        stats["dp_calls"]+=len(dps)
        stats["row_cells"]+=sum(dp.cells for dp in dps)
        lower=sum(w*dp.value for w,dp in zip(weights,dps))
        demands=set()
        for w,dp in zip(weights,dps):
            if w:demands.update(dp.demands())
        conflicted=next((r for r in sorted(n.retics) if all((p,r) in demands for p in n.pa[r])),None)
        if conflicted is None:
            tree=n.complete(demands)
            roots=[dp.best_edge for dp in dps]
            # Zero-weight genes can use any allowed root on the final shared tree.
            realized=sum(w*tree_dc(g,tree,e) for w,g,e in zip(weights,genes,roots))
            if realized != lower:
                raise AssertionError(("regular certificate did not attain relaxation",lower,realized))
            stats["regular_stops"]+=1
            return lower,tree,roots
        p,q=n.pa[conflicted]
        left=search(n.delete((p,conflicted)))
        right=search(n.delete((q,conflicted)))
        return left if left[0]<=right[0] else right
    score,tree,roots=search(network)
    return {"score":str(score),"tree":tree.serial(),"roots":[list(e) for e in roots],"stats":stats}


def displayed_trees(n):
    for choices in product(*(n.pa[r] for r in sorted(n.retics))):
        yield n.complete(set(zip(choices,sorted(n.retics))))


def brute_force(n,genes,weights=None):
    weights=[Fraction(1)]*len(genes) if weights is None else [Fraction(w) for w in weights]
    best=None
    for t in displayed_trees(n):
        value=sum(w*min(tree_dc(g,t,e) for e in g.allowed) for w,g in zip(weights,genes))
        if best is None or value<best:best=value
    return best


def main():
    data=json.load(sys.stdin)
    def labels(obj):return {int(k):v for k,v in obj.items()}
    n=Network(data["network"]["edges"],labels(data["network"]["labels"]))
    gs=[Gene(g["edges"],labels(g["labels"]),g.get("allowed_roots")) for g in data["genes"]]
    json.dump(solve(n,gs,data.get("weights")),sys.stdout,indent=2)
    print()


if __name__=="__main__":main()
