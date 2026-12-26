"""Independent oracle: insert each labelled leaf on all graph edges."""
from collections import Counter
from itertools import combinations
from random import Random

from stand import count_stand, bits


def trees(n):
    graphs = [[(0,-1), (1,-1), (2,-1)]]
    for label in range(3,n):
        internal = 1-label
        graphs = [g[:i]+g[i+1:]+[(u,internal),(v,internal),(label,internal)]
                  for g in graphs for i,(u,v) in enumerate(g)]
    return graphs


def splits_of(graph, n, anchor):
    neighbors = {}
    for u,v in graph:
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    splits = set()
    def descend(u, parent):
        cluster = 1 << u if u >= 0 else 0
        for child in neighbors[u]:
            if child != parent:
                cluster |= descend(child, u)
        splits.add(cluster)
        return cluster
    descend(neighbors[anchor][0], anchor)
    return splits


def displayed(splits, left, right):
    labels = left | right
    return any((c & labels) in (left, right) for c in splits)


def backbone_splits(node, anchor):
    # Compute required backbone restrictions by its edges, including the root.
    clusters = []
    def visit(v):
        if isinstance(v, int):
            s = 1 << v
        else:
            s = visit(v[0]) | visit(v[1])
        clusters.append(s)
        return s
    whole = visit(node) | (1 << anchor)
    return [(s, whole ^ s) for s in clusters if min(s.bit_count(), (whole ^ s).bit_count()) >= 2]


def main():
    rng = Random(48)
    tests = 0
    for n in range(4,8):
        anchor = n-1
        graphs = [splits_of(g, n, anchor) for g in trees(n)]
        for m in range(2, n):
            core = [0,1]
            for label in range(2,m):
                core = [label,core]
            forced = backbone_splits(core, anchor)
            for j in range(42):
                profile = []
                if j == 1:  # deliberately incompatible pair
                    profile = [([0,1],[2,3]), ([0,2],[1,3])]
                elif j > 1:
                    for _ in range(j % 8):
                        size = rng.randint(4,n)
                        labels = rng.sample(range(n), size)
                        k = rng.randint(2,size-2)
                        profile.append((labels[:k],labels[k:]))
                requirements = forced + [(bits(a),bits(b)) for a,b in profile]
                stand = [s for s in graphs if all(displayed(s,a,b) for a,b in requirements)]
                frequencies = Counter(c for s in stand for c in s)
                size, result = count_stand(n,anchor,core,profile)
                assert (size, result) == (len(stand),dict(frequencies)), (n,m,j)
                tests += 1
    # Four unanchored incident subtrees and a balanced backbone topology.
    n=7; core=[[0,3],[2,5]]; qs=[([0,1],[4,6])]
    req=backbone_splits(core,6)+[(bits(a),bits(b)) for a,b in qs]
    stand=[s for g in trees(n) if all(displayed(s:=splits_of(g,n,6),a,b) for a,b in req)]
    assert count_stand(n,6,core,qs)==(len(stand),dict(Counter(c for s in stand for c in s)))
    print(f"{tests+1} profiles: exact counts and every split multiplicity agree with edge insertion.")
    # The table remains small while distinct placements increase polynomially in n at fixed deficit.
    n=74; core=[0,1]
    for label in range(2,68):
        core=[core,label]
    size,_=count_stand(n,73,core,[])
    expected=1
    for k in range(69,74):
        expected*=2*k-3
    assert size==expected
    print(f"74 taxa, 5 outside a 69-taxon backbone: {size:,} supertrees.")
    order = [0, 1, None]
    for x in range(2,1100):
        order.extend([x,None])
    size, frequencies = count_stand(1101,1100,{"postorder":order},[])
    assert size == 1 and len(frequencies) == 2199
    print("Flat postorder: 1,101-taxon caterpillar and every split checked.")

if __name__=="__main__":
    main()
