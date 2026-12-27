"""Compare the interval algorithm with all small triangulations and graph switchings."""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from blob import PAIRINGS, present_splits
from run import classify, parse, solve
from planar import Polygon, infer, observed_order, support_quartets


def fixed_polygon(vertices):
    # Only internal diagonals are constrained. The final side is a boundary edge.
    def possible(i,j):
        return (j-i == 1 or i == 0 and j == len(vertices)-1 or
                vertices[i]%2 or vertices[j]%2)

    @lru_cache(None)
    def divide(i,j):
        if j-i == 1:
            return ((),)
        if not possible(i,j):
            return ()
        result = []
        for mid in range(i+1,j):
            tri = ((vertices[i],vertices[mid],vertices[j]),)
            for left in divide(i,mid):
                for right in divide(mid,j):
                    result.append(tri + left + right)
        return tuple(result)
    yield from divide(0,len(vertices)-1)


def each(order):
    n = len(order)
    for flags in product((False,True), repeat=n):
        polygon = tuple(i for i in range(2*n) if not i%2 or flags[i//2])
        for faces in fixed_polygon(polygon):
            yield Polygon(order,faces)


def distances(adj,u):
    d = {u:0}
    queue = deque([u])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in d:
                d[v] = d[u]+1
                queue.append(v)
    return d


def graph_trials(polygon):
    n = len(polygon.order)
    edges, arcs = polygon.dual()
    size = n + len(polygon.faces) + len(polygon.hybrids)
    adj = [set() for _ in range(size)]
    for a,b in edges + arcs:
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    assert all(len(vs) == (1 if i<n else 3) for i,vs in enumerate(adj))
    assert len(distances(adj,0)) == size
    # Check that every non-pendant edge is on a cycle.
    for a,b in edges + arcs:
        if min(a,b) >= n:
            adj[a].remove(b)
            adj[b].remove(a)
            assert len(distances(adj,a)) == size
            adj[a].add(b)
            adj[b].add(a)

    groups = defaultdict(list)
    for u,v in arcs:
        groups[v].append(u)
    assert len(groups) == len(polygon.hybrids)
    assert all(len(ns) == 2 for ns in groups.values())
    clusters = [list(zip(us,[v,v])) for v,us in sorted(groups.items())]
    rank = {x:i for i,x in enumerate(polygon.order)}
    rows = list(combinations(sorted(polygon.order),4))
    for cuts in product(*clusters):
        result = {}
        for a,b in cuts:
            adj[a].remove(b)
            adj[b].remove(a)
        assert sum(map(len,adj)) == 2*(size-1)
        d = [distances(adj,i) for i in range(n)]
        assert all(len(row) == size for row in d)
        for q in rows:
            x = [rank[t] for t in q]
            scores = [d[x[a]][x[b]]+d[x[c]][x[e]] for (a,b),(c,e) in PAIRINGS]
            low,middle,top = sorted(scores)
            assert low < middle == top
            result[q] = 1 << scores.index(low)
        for a,b in cuts:
            adj[a].add(b)
            adj[b].add(a)
        yield result


def graph_table(polygon):
    result = defaultdict(int)
    for trial in graph_trials(polygon):
        for q,bit in trial.items():
            result[q] |= bit
    return dict(result)


def order_signature(order):
    x = order.index(min(order))
    row = order[x:] + order[:x]
    return min(row, (row[0],*reversed(row[1:])))


def exhaustive(n):
    order = tuple(range(n))
    seen = {}
    count = 0
    for poly in each(order):
        count += 1
        table = graph_table(poly)
        target = present_splits(order,table)
        assert poly.support() == target
        assert dict(support_quartets(order,target)) == table
        assert order_signature(observed_order(order,table)) == order
        key = tuple(sorted(table.items()))
        seen[key] = min(seen.get(key,n),len(poly.hybrids))
    for rows, minimum in seen.items():
        table = dict(rows)
        answer = infer(order, table)
        assert len(answer.hybrids) == minimum
        assert graph_table(answer) == table
    return count, len(seen), max(seen.values())


def table_from_skeleton(polygon):
    # Each hybrid contributes the same extra terminal length to every pair sum.
    # Drop that length. Its possible starting points are the two tree parents.
    n = len(polygon.order)
    edges,arcs = polygon.dual()
    adj = defaultdict(set)
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    choices = {name: [i] for i,name in enumerate(polygon.order)}
    for u,h in arcs:
        child, = adj[h]
        assert child < n
        if choices[polygon.order[child]] == [child]:
            choices[polygon.order[child]] = []
        choices[polygon.order[child]].append(u)
    d = {u:distances(adj,u) for options in choices.values() for u in options}
    table = {}
    for q in combinations(sorted(polygon.order),4):
        mask = 0
        for x in product(*(choices[v] for v in q)):
            scores = [d[x[a]][x[b]]+d[x[c]][x[e]] for (a,b),(c,e) in PAIRINGS]
            low,second,last = sorted(scores)
            assert low < second == last
            mask |= 1 << scores.index(low)
        table[q] = mask
    return table


def fan(n,hybrids):
    # Fan about the gap between the copies of taxon 0.
    rim = [i for i in range(2,2*n) if not i%2 or i//2 in hybrids] + [0]
    return {tuple(sorted((1,u,v))) for u,v in zip(rim,rim[1:])}


def check_fans():
    checked = 0
    for n in range(4,8):
        order = tuple(range(n))
        reference = list(graph_trials(Polygon(order,tuple(sorted(fan(n,{0}))))))
        for flags in product((False,True), repeat=n-1):
            h = {0} | {i for i,v in enumerate(flags,1) if v}
            poly = Polygon(order,tuple(sorted(fan(n,h))))
            assert set(poly.hybrids) == h
            assert list(graph_trials(poly)) == [
                table for table in reference for _ in range(2**(len(h)-1))]
            checked += 1
    return checked


def shuffled(rng,n):
    order = list(range(n))
    rng.shuffle(order)
    hybrids = {0} | set(rng.sample(range(1,n),rng.randrange(n//2,n)))
    faces = fan(n,hybrids)
    for _ in range(12*n):
        sides = defaultdict(list)
        for face in sorted(faces):
            for edge in combinations(face,2):
                sides[edge].append(face)
        a,b = rng.choice([key for key,v in sides.items() if len(v)==2])
        old = sides[a,b]
        u,v = sorted(set().union(*old) - {a,b})
        if u%2 or v%2:
            faces.difference_update(old)
            faces.update(tuple(sorted((x,u,v))) for x in (a,b))
    return Polygon(tuple(order),tuple(sorted(faces)))


def relabeled():
    rng = Random(70231)
    checked = 0
    for n in (7,9,12,16,21):
        for _ in range(5):
            poly = shuffled(rng,n)
            expected = table_from_skeleton(poly)
            if n < 10:
                assert graph_table(poly) == expected
            assert dict(support_quartets(poly.order,poly.support())) == expected
            answer = infer(poly.order,expected)
            assert order_signature(answer.order) == order_signature(poly.order)
            assert len(answer.hybrids) <= len(poly.hybrids)
            assert table_from_skeleton(answer) == expected
            checked += 1
    return checked


def table_space(n):
    labels = tuple(range(n))
    observed = {}
    for order in permutations(labels):
        if order == order_signature(order):
            for poly in each(order):
                t = tuple(graph_table(poly).values())
                observed[t] = min(observed.get(t,n),len(poly.hybrids))
    rejected = 0
    for t in product(range(1,7), repeat=len(list(combinations(labels,4)))):
        data = dict(zip(combinations(labels,4),t))
        try:
            answer = infer(labels,data)
        except ValueError:
            assert t not in observed
            rejected += 1
        else:
            assert len(answer.hybrids) == observed[t]
            assert graph_table(answer) == data
    return {"accepted":len(observed), "rejected":rejected}


def example():
    return Polygon(tuple(range(6)), (
        (0,2,11),(2,3,11),(3,7,11),(3,4,7),(4,6,7),(7,8,11),(8,10,11)
    ))


def formats():
    fixture = json.loads(Path(__file__).with_name("six.json").read_text())
    true = graph_table(example())
    assert parse(fixture)[1] == true
    assert len(solve(fixture)["hybrid_leaves"]) == 3
    data = [[q,[2048 if k in codes else 0 for k in range(3)]] for q,codes in fixture["quartets"]]
    for q,row in data:
        if sum(row) == 2048:
            row[row.index(2048)] = 4096
    raw = {"taxa":fixture["taxa"],"counts":data}
    assert parse(raw)[1:] == (true,231)
    assert solve(raw)["faces"] == solve(fixture)["faces"]
    assert classify({0:[9,7,4]},3)[0][0] == 1
    small = {"taxa":list("ABCD"),"quartets":[[list("ACDB"),[1,2]]]}
    assert parse(small)[1][tuple("ABCD")] == 5
    reordered = {"taxa":list("ABCD"),"counts":[[list("ACDB"),[4,54,42]]]}
    assert parse(reordered)[1:] == (parse(small)[1], 27)
    for level in (1,2):
        assert len(solve(small,level)["hybrid_leaves"]) == level
        try:
            solve(fixture,level)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a level below the minimum")
    for invalid in (
        {}, {"counts":[]}, {"quartets":small["quartets"]*2},
        {"quartets":[[[0,1,2,3],[1,1]]]}, {"quartets":[[[0,1,2,3],[1,0,2]]]},
        {"counts":[[[0,1,2,3],[1,2,-2]]]}, {"counts":[[[0,1,2,3],[2,2,2]]]},
        {"counts":[[[0,1,2,3],[0,3,1]],[[0,1,2,4],[6,1,0]]]},
        {"quartets":[[[0,1,2,3],[1]]]}, {"counts":[],"quartets":[]},
    ):
        try:
            solve({"taxa":[0,1,2,3],**invalid})
        except ValueError:
            pass
        else:
            raise AssertionError("malformed or unrealizable input accepted")


def verify():
    formats()
    return {
        "polygons_classes_max_minimum": {n:exhaustive(n) for n in (4,5,6)},
        "arbitrary_tables": {n:table_space(n) for n in (4,5)},
        "ambiguity_fans":check_fans(),
        "hybrid_rich_trials":relabeled(),
    }


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
