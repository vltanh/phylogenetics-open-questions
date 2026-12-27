#!/usr/bin/env python3
"""Independent exact checks. The calculator accepts a JSON file of quartet counts.

The graph enumerator, path-distance routine, and all-ties NJ implementation are
independent of the split-coordinate representation used in the Lean proofs.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json


def canon(side, n):
    side = frozenset(side)
    return frozenset(range(n)) - side if 0 in side else side


def adjacent(edges):
    a = {}
    for x, y, w in edges:
        a.setdefault(x, []).append((y, F(w)))
        a.setdefault(y, []).append((x, F(w)))
    return a


def distances(edges, n):
    a = adjacent(edges)
    d = {}
    for x in range(n):
        todo = [(x, None, F(0))]
        while todo:
            y, parent, length = todo.pop()
            if y >= 0:
                d[x, y] = length
            todo.extend((z, y, length + w) for z, w in a[y] if z != parent)
    return d


def graph_cherries(edges, n):
    a = adjacent(edges)
    return {frozenset((i, j)) for i, j in combinations(range(n), 2)
            if a[i][0][0] == a[j][0][0]}


def graph_splits(edges, n):
    a = adjacent(edges)
    result = set()
    for x, y, _ in edges:
        seen, todo = {y}, [x]
        while todo:
            z = todo.pop()
            if z in seen:
                continue
            seen.add(z)
            todo.extend(v for v, _ in a[z] if v not in seen)
        side = {v for v in seen if 0 <= v < n and v != y}
        if y >= 0:
            side.discard(y)
        if 2 <= len(side) <= n - 2:
            result.add(canon(side, n))
    return frozenset(result)


def binary_trees(n):
    trees = [[(-1, 0, 1), (-1, 1, 1), (-1, 2, 1)]]
    for leaf in range(3, n):
        new = []
        for edges in trees:
            for j, (x, y, _) in enumerate(edges):
                vertex = 1 - leaf
                new.append(edges[:j] + edges[j + 1:] +
                           [(x, vertex, 1), (vertex, y, 1), (vertex, leaf, 1)])
        trees = new
    return trees


def contrasts(d, a, b, x, y):
    return (d[a, b] + d[x, y] - d[a, x] - d[b, y],
            d[a, b] + d[x, y] - d[a, y] - d[b, x])


def original_tests(d, cherries, n):
    return all(max(contrasts(d, *sorted(c), x, y)) < 0
               for c in cherries for x, y in combinations(set(range(n)) - c, 2))


def quartet_topology(d, leaves):
    a, b, c, e = leaves
    sums = (d[a, b] + d[c, e], d[a, c] + d[b, e], d[a, e] + d[b, c])
    lo = min(sums)
    return tuple(i for i, value in enumerate(sums) if value == lo)


def q_scores(d, active):
    rows = {i: sum(d[i, j] for j in active) for i in active}
    return {(i, j): (len(active) - 2) * d[i, j] - rows[i] - rows[j]
            for i, j in combinations(sorted(active), 2)}


def nj_all(d, n, active=None, clusters=None, formed=frozenset(), trace=()):
    """All exact tied choices, using the Studier and Keppler NJ update."""
    if active is None:
        active = frozenset(range(n))
        clusters = {i: frozenset((i,)) for i in active}
    if len(active) <= 3:
        return [(formed, trace)]
    scores = q_scores(d, active)
    minimum = min(scores.values())
    outputs = []
    for (i, j), value in scores.items():
        if value != minimum:
            continue
        k = max(clusters) + 1
        rest = active - {i, j}
        reduced = {(a, b): d[a, b] for a in rest for b in rest}
        reduced[k, k] = F(0)
        for a in rest:
            reduced[k, a] = reduced[a, k] = (d[i, a] + d[j, a] - d[i, j]) / 2
        cluster = clusters[i] | clusters[j]
        split = canon(cluster, n)
        updated = formed | {split} if 2 <= len(split) <= n - 2 else formed
        outputs.extend(nj_all(reduced, n, rest | {k}, {**clusters, k: cluster},
                              updated, trace + ((i, j, value),)))
    return outputs


def balanced_graph(alpha=1, beta=2, gamma=1, pendant=None):
    pendant = pendant or [1] * 6
    return [(-4, -1, alpha), (-4, -2, beta), (-4, -3, gamma)] + [
        (-(i // 2 + 1), i, pendant[i]) for i in range(6)]


def target_graph():
    return [(-1, 0, 1), (-1, 1, 1), (-1, -2, 1), (-2, 2, 1),
            (-2, -3, 1), (-3, 3, 1), (-3, -4, 1), (-4, 4, 1), (-4, 5, 1)]


PAIRS = tuple(combinations(range(6), 2))


def linear_coefficients(function):
    """Recover a linear form exactly by evaluating the 15 standard basis maps."""
    out = []
    for a, b in PAIRS:
        d = {(i, j): F(int({i, j} == {a, b})) if i != j else F(0)
             for i in range(6) for j in range(6)}
        out.append(function(d))
    return tuple(out)


def certificate_forms():
    forms = []
    for a, b in PAIRS:
        forms.append((f"positive_{a}{b}", lambda d, a=a, b=b: d[a, b]))
    for a, b, c in combinations(range(6), 3):
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            forms.append((f"triangle_{x}{y}_{z}",
                          lambda d, x=x, y=y, z=z: d[x, z] + d[z, y] - d[x, y]))
    for a, b in ((0, 1), (4, 5)):
        for x, y in combinations(set(range(6)) - {a, b}, 2):
            for k in (0, 1):
                forms.append((f"original_{a}{b}_{x}{y}_{k}",
                              lambda d, a=a, b=b, x=x, y=y, k=k:
                              -contrasts(d, a, b, x, y)[k]))
    for i, j in PAIRS:
        if (i, j) != (2, 3):
            forms.append((f"score_{i}{j}", lambda d, i=i, j=j:
                          q_scores(d, range(6))[i, j] - q_scores(d, range(6))[2, 3]))
    return forms


def supported_row(values, r):
    """Quartet indices in ab|cd, ac|bd, ad|bc order."""
    if len(values) != 3 or r < 0:
        raise ValueError("Expected three entries and a nonnegative cutoff")
    def call(x,y,z):
        return abs(y-z) <= r or (abs(x-y) > r and abs(x-z) > r and
                                  (x-y > r or x-z > r))
    return frozenset(i for i,x in enumerate(values)
                     if call(x,values[(i+1)%3],values[(i+2)%3]))


def pairing(q, a, b):
    """Index of the partition in which a and b are together."""
    side = {a,b}
    if q[0] not in side:
        side = set(q)-side
    return q.index(next(v for v in side if v != q[0]))-1


def select_quartet(n, profile, q):
    calls = profile[q]
    if len(calls) == 1:
        return next(iter(calls))
    if len(calls) != 2:
        raise ValueError("Unresolved quartet")
    def double(labels):
        return len(profile[tuple(sorted(labels))]) == 2
    groups = {i:{i} for i in q}
    unseen, hybrid = [], None
    for x in sorted(set(range(n))-set(q)):
        hits = [i for i in q if double((set(q)-{i}) | {x})]
        if len(hits) == 1:
            groups[hits[0]].add(x)
        elif len(hits) == 3:
            h, = set(q)-set(hits)
            if hybrid is not None and hybrid != h:
                raise ValueError("Disagreeing hybrid sectors")
            hybrid = h
            unseen.append(x)
        else:
            raise ValueError("Invalid replacement pattern")
    if hybrid is None:
        # Select the smaller possible partner of the least sector.
        a = min(q,key=lambda i:min(groups[i]))
        partners = [b for b in q if b != a and pairing(q,a,b) in calls]
        return pairing(q,a,min(partners,key=lambda i:min(groups[i])))
    fixed = next(i for i in q if i != hybrid)
    extra = {}
    for x in unseen:
        for y in extra:
            if not double((hybrid,fixed,x,y)):
                extra[y].add(x)
                break
        else:
            extra[x] = {x}
    groups.update(extra)
    path = sorted(set(groups)-{hybrid})
    middle = {}
    for triple in combinations(path,3):
        key = tuple(sorted((*triple,hybrid)))
        if len(profile[key]) != 2:
            raise ValueError("Missing hybrid quartet")
        mid, = (a for a in triple if pairing(key,hybrid,a) not in profile[key])
        middle[frozenset(triple)] = mid
    ends = set(path)-set(middle.values())
    if len(ends) != 2:
        raise ValueError("Invalid betweenness")
    start = min(ends,key=lambda i:min(groups[i]))
    def position(x):
        if x == start:
            return 0
        return 1+sum(middle[frozenset((start,y,x))]==y for y in path if y not in (start,x))
    near = min((i for i in q if i != hybrid),key=position)
    choice = pairing(q,hybrid,near)
    if choice not in calls:
        raise ValueError("Inconsistent local resolution")
    return choice


def unit_distance(n, splits):
    return {(i,j):F(0 if i==j else
                    2+sum((i in s)!=(j in s) for s in splits))
            for i in range(n) for j in range(n)}


def decode(n, profile):
    """Select a displayed tree for a population profile. Check all reconstructed quartets."""
    calls = {q:select_quartet(n,profile,q) for q in combinations(range(n),4)}
    splits = set()
    for a,b in combinations(range(1,n),2):
        block = {a,b}
        for k in range(1,n):
            if k in (a,b):
                continue
            key = tuple(sorted((0,a,b,k)))
            if calls[key] != pairing(key,a,b):
                block.add(k)
        if len(block) <= n-2:
            splits.add(frozenset(block))
    if (len(splits)!=n-3 or any(a&b and not (a<=b or b<=a)
                               for a,b in combinations(splits,2))):
        raise ValueError("Invalid cluster system")
    D = unit_distance(n,splits)
    if any(quartet_topology(D,q)!=(value,) for q,value in calls.items()):
        raise ValueError("Incompatible selected quartets")
    return frozenset(splits), D


def estimate(n, counts):
    """Input is a complete table of unrooted quartet counts with common sample size."""
    from math import isqrt
    if (type(n) is not int or n < 4 or
            any(any(type(x) is not int for x in q) for q in counts) or set(counts)!=set(combinations(range(n),4))):
        raise ValueError("One count row per four-set on labels 0 through n-1 is required")
    if any(len(row)!=3 or any(type(v) is not int or v<0 for v in row)
           for row in counts.values()):
        raise ValueError("Expected nonnegative integer counts")
    m = sum(next(iter(counts.values())))
    if m<=0 or any(sum(row)!=m for row in counts.values()):
        raise ValueError("Expected nonnegative integer counts of a common positive total")
    radius = F(m,isqrt(isqrt(m)))
    profile = {q:supported_row(row,radius) for q,row in counts.items()}
    try:
        splits,D = decode(n,profile)
    except ValueError:
        splits = frozenset(frozenset(range(1,k+1)) for k in range(2,n-1))
        return splits, unit_distance(n,splits), True
    return splits,D,False


def calculator(path):
    with open(path) as file:
        data = json.load(file)
    n = data["n"]
    counts = {tuple(row[:4]):tuple(row[4:]) for row in data["counts"]}
    if len(counts)!=len(data["counts"]):
        raise ValueError("Repeated quartet")
    splits,D,fallback = estimate(n,counts)
    print(json.dumps({"fallback":fallback, "splits":sorted(sorted(s) for s in splits),
                      "D":[[int(D[i,j]) for j in range(n)] for i in range(n)]},indent=2))


def estimator_checks():
    """Build displayed trees by deleting alternate cycle edges in explicit cactus graphs."""
    from random import Random
    rng = Random(5804)
    trials = 0
    def run(n, graphs):
        nonlocal trials
        trials += 1
        split_sets = {graph_splits(g,n) for g in graphs}
        matrices = [distances(g,n) for g in graphs]
        counts = {}
        for q in combinations(range(n),4):
            support = {quartet_topology(d,q)[0] for d in matrices}
            assert len(support) in (1,2)
            # Synthetic frequencies test equality decisions, including a low singleton.
            a,b,c = [*sorted(support), *sorted(set(range(3))-support)]
            table = [0,0,0]
            if len(support)==1:
                table[a],table[b],table[c] = (4000,3000,3000) if sum(q)%2 else (2000,4000,4000)
            else:
                table[a],table[b],table[c] = (5000,3500,1500)
            counts[q] = tuple(100*x for x in table)
            assert supported_row(table,F(1,5))==support
        splits,D,fallback = estimate(n,counts)
        assert not fallback and splits in split_sets
        for a,b,c,d in combinations(range(n),4):
            i, = quartet_topology(D,(a,b,c,d))
            order = ((b,c,d),(c,b,d),(d,b,c))[i]
            assert max(contrasts(D,a,*order)) <= -2
        if n<=7:
            assert {code for code,_ in nj_all(D,n)}=={splits}
        perturbed = {q:(row[0]+111,row[1]-222,row[2]+111) for q,row in counts.items()}
        assert estimate(n,perturbed)==(splits,D,False)
    for n in range(4,7):
        for edges in binary_trees(n):
            run(n,[edges])
    for m in range(4,10):
        for h in range(m):
            for cherries in (0,1,2):
                n = m+cherries
                labels = list(range(n))
                rng.shuffle(labels)
                nodes = [-1-i for i in range(m)]
                pendant = []
                for i,v in enumerate(nodes):
                    if i<cherries:
                        u = -m-i-1
                        pendant.extend([(v,u,1),(u,labels[i],1),(u,labels[m+i],1)])
                    else:
                        pendant.append((v,labels[i],1))
                graphs = [pendant+[(v,nodes[(i+1)%m],1) for i,v in enumerate(nodes) if i!=cut]
                          for cut in (h,(h-1)%m)]
                run(n,graphs)
    for m,k in ((4,4),(4,5),(5,6),(6,5),(7,7)):
        left,right = list(range(-1,-m-1,-1)),list(range(-m-1,-m-k-1,-1))
        n = m+k-2
        for h,j in product(range(m),range(k)):
            if h==j==0:
                continue
            labels = list(range(n))
            rng.shuffle(labels)
            fixed = [(left[0],right[0],1)] + [(v,x,1) for v,x in zip(left[1:]+right[1:],labels)]
            def cut(path,index):
                return [(v,path[(i+1)%len(path)],1) for i,v in enumerate(path) if i!=index]
            run(n,[fixed+cut(left,a)+cut(right,b)
                   for a,b in product((h,(h-1)%m),(j,(j-1)%k))])
    assert estimate(4,{(0,1,2,3):(1,1,1)})[2]
    for n, rows in [(4,{}), (4,{(0,1,2,3):(-1,2,0)}),
                    (4,{(0,1,2,3):(0,0,0)}), (4,{(0,1,2,3):(1,1)}),
                    (4,{(0,1,2,3):(True,1,1)}), (4,{(0,1,2,3.0):(1,1,1)})]:
        try:
            estimate(n,rows)
        except ValueError:
            continue
        raise AssertionError("Invalid input accepted")
    g,x1,x2,x3,x4 = F(1,3),F(18,19),F(9,10),F(1,2),F(9,10)
    assert 1-x1*((1-g)**2*x2+g*(1-g)*(3-x3)+g*g*x4)==0
    return trials


def main():
    n_pairs = 0
    trees_checked = 0
    for n in range(4, 7):
        trees = binary_trees(n)
        expected = {4: 3, 5: 15, 6: 105}[n]
        assert len(trees) == expected
        codes = [graph_splits(e, n) for e in trees]
        assert len(set(codes)) == expected
        metrics = [distances(e, n) for e in trees]
        cherries = [graph_cherries(e, n) for e in trees]
        quartets = list(combinations(range(n), 4))
        profiles = [tuple(quartet_topology(d, q) for q in quartets) for d in metrics]
        for ti, tc in enumerate(cherries):
            for ui, d in enumerate(metrics):
                assert original_tests(d, tc, n) == (tc <= cherries[ui])
                assert (profiles[ti] == profiles[ui]) == (codes[ti] == codes[ui])
                n_pairs += 1
        trees_checked += expected

    d = distances(balanced_graph(), 6)
    target = target_graph()
    assert graph_cherries(target, 6) == {frozenset((0, 1)), frozenset((4, 5))}
    assert original_tests(d, graph_cherries(target, 6), 6)
    scores = q_scores(d, range(6))
    assert scores[2, 3] == -36
    assert scores[0, 1] == scores[4, 5] == -32
    assert min(v for p, v in scores.items() if p != (2, 3)) == -32
    runs = nj_all(d, 6)
    assert len(runs) == 4
    assert {code for code, _ in runs} == {graph_splits(balanced_graph(), 6)}
    assert graph_splits(target, 6) not in {code for code, _ in runs}

    forms = certificate_forms()
    radii = []
    for name, function in forms:
        coeff = linear_coefficients(function)
        assert function(d) == sum(c * d[p] for c, p in zip(coeff, PAIRS))
        assert function(d) > 0
        radii.append((function(d) / sum(abs(c) for c in coeff), name))
    assert len(forms) == 113
    assert min(r for r, _ in radii) == F(1, 3)
    attaining = [name for r, name in radii if r == F(1, 3)]
    assert attaining == ["score_01", "score_45"]

    boundary = dict(d)
    for a, b in PAIRS:
        sign = (-1 if (a, b) == (0, 1) else
                1 if (a, b) == (2, 3) else
                1 if a in (0, 1) and b in (4, 5) else
                -1 if a in (2, 3) and b in (4, 5) else 0)
        boundary[a, b] = boundary[b, a] = d[a, b] + F(sign, 3)
    bs = q_scores(boundary, range(6))
    assert max(abs(boundary[p] - d[p]) for p in PAIRS) == F(1, 3)
    assert bs[0, 1] == bs[2, 3] == min(bs.values())
    assert all(f(boundary) > 0 for name, f in forms if not name.startswith("score_"))

    family_cases = 0
    for a, b, c in product((F(1, 3), F(1), F(2), F(7, 2)), repeat=3):
        p = [F(i + 1, 3) for i in range(6)]
        fd = distances(balanced_graph(a, b, c, p), 6)
        qs = q_scores(fd, range(6))
        common = -2 * sum(p) - 4 * (a + b + c)
        assert qs[0, 1] == common - 4 * a
        assert qs[2, 3] == common - 4 * b
        assert qs[4, 5] == common - 4 * c
        winners = {pair for pair, q in qs.items() if q == min(qs.values())}
        assert winners == {pair for pair, w in zip(((0, 1), (2, 3), (4, 5)), (a, b, c))
                           if w == max(a, b, c)}
        assert {code for code, _ in nj_all(fd, 6)} == {graph_splits(balanced_graph(), 6)}
        family_cases += 1

    print(json.dumps({"status": "passed", "literal_binary_trees": trees_checked,
                      "exhaustive_ordered_tree_pairs": n_pairs,
                      "complete_NJ_tie_traces": len(runs),
                      "strict_linear_certificate_forms": len(forms),
                      "sharp_radius": "1/3", "positive_family_instances": family_cases,
                      "tree_metric_source": "independent weighted graph paths",
                      "estimator_trials": estimator_checks()}, indent=2))


if __name__ == "__main__":
    import sys
    if len(sys.argv)==1:
        main()
    elif len(sys.argv)==2:
        calculator(sys.argv[1])
    else:
        raise SystemExit("Use verify.py [counts.json]")
