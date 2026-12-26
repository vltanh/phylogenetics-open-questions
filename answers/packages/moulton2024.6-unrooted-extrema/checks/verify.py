"""Exact checks on actual graphs, independent of the Lean path representation.

Enumerates every unlabelled phylogenetic tree with 3..9 leaves, including
multifurcations. Checks the original pair-distance Pauplin formula, all four
extrema, completeness, positive edge weights and the pairwise ranking criterion.
"""
from fractions import Fraction as F
from math import prod
import networkx as nx


def limits(n):
    return F(n-1,2), F(2**(n-2),n-1), F(n-3,4*(n-1)), (
        F(0) if n<=3 else F(1,24) if n==4 else F(1,16) if n==5 else F(11,160))


def coefficients(g):
    leaves=[v for v in g if g.degree(v)==1]
    paths={(x,y):nx.shortest_path(g,x,y) for x in leaves for y in leaves if x!=y}
    lam={(x,y):F(1,prod(g.degree(v)-1 for v in p[1:-1])) for (x,y),p in paths.items()}
    out={}
    for u,v in g.edges:
        side=set(nx.node_connected_component(nx.subgraph_view(g,filter_edge=lambda a,b:
            {a,b}!={u,v}),u))
        for x in leaves:
            same={y for y in leaves if (y in side)==(x in side)}
            endpoint=u if x in side else v
            path=nx.shortest_path(g,x,endpoint)
            q=prod(g.degree(z)-1 for z in path[1:])
            c=len(same)
            pa=F(1,2*q)
            fp=F(1,2*c)
            literal=sum((lam[x,y] for y in leaves if y not in same),F(0))/2
            assert literal==pa,(g.edges,x,(u,v),literal,pa)
            assert 1<=q<=2**(c-1)
            assert c==1 or q>=2
            out[x,(u,v)]=(pa,fp)
        assert sum(out[x,(u,v)][0] for x in leaves)==1
        assert sum(out[x,(u,v)][1] for x in leaves)==1
    return leaves,out


def concentration(a,j,r):
    d=a[j]-r
    assert d>0
    b=sum(a,F(0))/len(a)
    eps=d/(2*(abs(b-a[j])+d+1))
    w=[(1-eps if i==j else 0)+eps/len(a) for i in range(len(a))]
    assert all(z>0 for z in w) and sum(w)==1
    assert sum(x*y for x,y in zip(w,a))>r
    return w


def rankings(g, leaves, data):
    """Test both orders of each pair using the actual edge coefficients."""
    edges = list(g.edges)
    pendant = {x: next(e for e in edges if x in e) for x in leaves}
    neighbour = {x: next(iter(g[x])) for x in leaves}
    star = len(set(neighbour.values())) == 1

    def scores(x, weights):
        return tuple(sum(weights[e]*data[x, e][i] for e in edges) for i in range(2))

    def boost(deficit, gain):
        assert gain > 0
        return max(F(0), deficit/gain + 1)

    for x in leaves:
        assert all(data[x, e][0] == data[x, e][1] for e in edges) == star
        u = neighbour[x]
        for y in leaves:
            if x == y:
                continue
            i, l = pendant[x], pendant[y]
            if u == neighbour[y]:
                cross = (F(1, 2*(g.degree(u)-1)), F(1, 2*(len(leaves)-1)))
                assert data[x, l] == data[y, i] == cross
                assert data[x, i] == data[y, l] == (F(1, 2), F(1, 2))
                assert all(data[x, e] == data[y, e] for e in edges if e not in (i, l))
                continue
            toward_y = nx.shortest_path(g, u, y)[1]
            j = next(e for e in edges if u in e and x not in e and toward_y not in e)
            px, fx = data[x, j]
            py, fy = data[y, j]
            assert fx == fy and py < px and fx < px
            w = dict.fromkeys(edges, F(1))
            w[l] += boost(scores(x, w)[1]-scores(y, w)[1], data[y, l][1]-data[x, l][1])
            pa_x, fp_x = scores(x, w)
            pa_y, _ = scores(y, w)
            w[j] += boost(pa_y-pa_x, px-py) + boost(fp_x-pa_x, px-fx)
            pa_x, fp_x = scores(x, w)
            pa_y, fp_y = scores(y, w)
            assert min(w.values()) > 0 and pa_y < pa_x and fp_x < fp_y and fp_x < pa_x


def main():
    seen={n:0 for n in range(3,10)}
    maxima={n:[None]*4 for n in seen}
    edge_cases=0
    positive_checks=0
    for vertices in range(4,17):
        for g in nx.nonisomorphic_trees(vertices):
            ds=[d for _,d in g.degree]
            n=ds.count(1)
            if n not in seen or 2 in ds:
                continue
            seen[n]+=1
            leaves,data=coefficients(g)
            rankings(g, leaves, data)
            lim=limits(n)
            for pa,fp in data.values():
                got=(pa/fp,fp/pa,pa-fp,fp-pa)
                assert all(x<=y for x,y in zip(got,lim)),(n,g.edges,got,lim)
                for i,x in enumerate(got):
                    if maxima[n][i] is None or maxima[n][i]<x:maxima[n][i]=x
                edge_cases+=1
            # Check strict-positive approximations on one focal taxon of every tree.
            x=leaves[0]
            ab=[data[x,e] for e in g.edges]
            for a,b in [(0,1),(1,0)]:
                gaps=[z[a]-z[b] for z in ab]
                j=max(range(len(ab)),key=gaps.__getitem__)
                w=concentration(gaps,j,gaps[j]-F(1,100))
                assert sum(w[i]*(ab[i][a]-ab[i][b]) for i in range(len(ab)))>gaps[j]-F(1,100)
                ratios=[z[a]/z[b] for z in ab]
                j=max(range(len(ab)),key=ratios.__getitem__)
                r=ratios[j]-F(1,100)
                w=concentration([z[a]-r*z[b] for z in ab],j,F(0))
                assert sum(w[i]*ab[i][a] for i in range(len(ab)))/sum(w[i]*ab[i][b] for i in range(len(ab)))>r
                positive_checks+=2
    for n in seen:
        assert tuple(maxima[n])==limits(n),(n,maxima[n],limits(n))
    print('All unlabelled phylogenetic trees, with arbitrary vertex degrees:')
    print(seen)
    print(f'{sum(seen.values())} trees; {edge_cases} exact leaf-edge cases; {positive_checks} strict-positive checks.')
    print('Graph coefficients, completeness, sharp extrema and pairwise rankings passed.')


if __name__=='__main__':main()
