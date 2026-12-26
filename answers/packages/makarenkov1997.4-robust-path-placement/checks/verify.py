"""Cross-check the sweep with exact line arrangements and direct normal equations."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from placement import fit, sweep


def intersections(lines):
    for (a,b,c),(d,e,f) in combinations(lines,2):
        det = a*e-b*d
        if det:
            yield F(c*e-b*f,det), F(a*f-c*d,det)


def brute(coords,rows,kind):
    all_data = [(s,y,w) for s,row in zip(coords,rows) for y,w in row if w]
    best = None
    for l,r in zip(coords,coords[1:]):
        data = [(1 if s<=l else -1,y+(s if s<=l else -s),w) for s,y,w in all_data]
        # Lines a*x + b*h = c. The true residual is b*h+a*x-c.
        border = [(1,0,l),(1,0,r),(0,1,0)]
        lines = list(border)
        if kind == "square":
            W = sum(w for a,c,w in data)
            A = sum(w*a for a,c,w in data)
            X = sum(w*a*c for a,c,w in data)
            Y = sum(w*c for a,c,w in data)
            # The two normal equations give the interior stationary point. Each
            # face adds its one free derivative: x fixed uses the h equation.
            lines += [(W,A,X),(A,W,Y)]
        else:
            lines += [(a,1,c) for a,c,w in data]
            if kind == "max":
                for (a,c,_),(b,e,_) in combinations(data,2):
                    lines.extend(((a-b,0,c-e),(a+b,2,c+e)))
        for x,h in intersections(lines):
            if not (l <= x <= r and h >= 0):
                continue
            errors = [(abs(h+abs(s-x)-y),w) for s,y,w in all_data]
            if kind=="max":
                loss = max((e for e,w in errors),default=0)
            elif kind=="absolute":
                loss = sum(w*e for e,w in errors)
            else:
                loss = sum(w*e**2 for e,w in errors)
            best = loss if best is None else min(best,loss)
    return best


def recovered_distances(edges, n):
    graph = {}
    for a,b,w in edges:
        graph.setdefault(a,[]).append((b,w))
        graph.setdefault(b,[]).append((a,w))
    matrix = []
    for source in range(n):
        d = {source:F(0)}
        todo = [source]
        for u in todo:
            for v,w in graph[u]:
                if v not in d:
                    d[v]=d[u]+w
                    todo.append(v)
        matrix.append([d[x] for x in range(n)])
    return matrix


def main():
    rng = Random(199704)
    cases=0
    for j in range(140):
        coords=[F(0)]
        for _ in range(rng.randint(1,4)):
            coords.append(coords[-1]+rng.randint(0,4))
        rows=[[] for _ in coords]
        for _ in range(rng.randint(0,7)):
            rows[rng.randrange(len(rows))].append((F(rng.randint(-4,9),2),F(rng.randint(0,4),2)))
        for kind in ("square","absolute","max"):
            loss,index,x,h=sweep(coords,rows,kind)
            assert loss==brute(coords,rows,kind), (coords,rows,kind,loss,brute(coords,rows,kind))
            assert coords[index]<=x<=coords[index+1] and h>=0
            cases+=1
    exact=0
    for n in range(3,10):
        edges=[(0,1,F(2))]
        for new in range(2,n):
            j=rng.randrange(len(edges))
            a,b,w=edges.pop(j)
            split=w/2
            joint=n+new
            edges.extend(((a,joint,split),(joint,b,w-split),(joint,new,F(rng.randint(1,5)))))
        D=recovered_distances(edges,n)
        for first,last in ((0,n-1),(n-1,0),(1,2)):
            for kind in ("square","absolute","max"):
                _,tree,costs=fit(D,first=first,last=last,kind=kind)
                assert all(c==0 for c in costs) and recovered_distances(tree,n)==D
                exact+=1
    print(f"{cases} exact optimization comparisons and {exact} full tree-metric reconstructions")


if __name__=="__main__":
    main()
