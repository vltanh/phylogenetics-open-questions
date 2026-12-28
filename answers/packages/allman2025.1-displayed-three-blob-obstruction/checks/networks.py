"""Check the tripod criteria directly on switched directed multigraphs."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import subprocess

from metric import analyze, arms, missing_pair

BASE = [(4, 3), (4, 2), (3, 0), (3, 1)]


def acyclic(edges):
    nodes = {x for e in edges for x in e}
    while nodes:
        active = nodes - {v for u, v in edges if u in nodes}
        if not active:
            return False
        nodes -= active
    return True


def graft(edges, i, j):
    a = max(max(e) for e in edges) + 1
    b = a + 1
    u, v = edges[i]
    x, y = edges[j]
    kept = [e for k, e in enumerate(edges) if k not in (i, j)]
    if i == j:
        extra = [(u,a), (a,b), (a,b), (b,v)]
    else:
        extra = [(u,a), (a,v), (x,b), (b,y), (a,b)]
    return kept + extra


def examples():
    rng = Random(711)
    yield BASE
    for i, j in product(range(len(BASE)), repeat=2):
        edges = graft(BASE, i, j)
        if acyclic(edges):
            yield edges
    for h in range(2, 6):
        for _ in range(14):
            edges = BASE
            for _ in range(h):
                while True:
                    i = rng.randrange(len(edges))
                    j = rng.randrange(len(edges))
                    trial = graft(edges, i, j)
                    if acyclic(trial):
                        edges = trial
                        break
            yield edges


def path(edges, indices, start, end):
    graph = defaultdict(list)
    for k in indices:
        u, v = edges[k]
        graph[u].append((v,k))
        graph[v].append((u,k))
    todo = [(start, ())]
    seen = {start}
    while todo:
        x, arcs = todo.pop()
        if x == end:
            return set(arcs)
        for y, k in graph[x]:
            if y not in seen:
                seen.add(y)
                todo.append((y, (*arcs,k)))
    return None


def trivial(edges):
    labels = list(range(3))
    nodes = {x for e in edges for x in e}
    for x in nodes - set(labels):
        others = [k for k, e in enumerate(edges) if x not in e]
        if all(path(edges, others, i, j) is None for i, j in combinations(labels, 2)):
            return True
    return False


def samples(edges):
    heads = defaultdict(list)
    for k, (_,v) in enumerate(edges):
        heads[v].append(k)
    fixed = {a[0] for a in heads.values() if len(a) == 1}
    for selected in product(*heads.values()):
        paths = [path(edges, selected, i, j) for i, j in combinations(range(3), 2)]
        ab, ac, bc = paths
        assert all(isinstance(s, set) for s in paths)
        trip = (ab & ac, ab & bc, ac & bc)
        weight = F(1)
        for choices in heads.values():
            if len(choices) == 2:
                weight *= F(2,5) if choices[0] in selected else F(3,5)
        yield fixed, paths, trip, weight


def test(edges, full):
    switched = list(samples(edges))
    fixed = switched[0][0]
    probs = [w for _, _, _, w in switched]
    assert sum(probs) == 1
    truth = trivial(edges)
    flex = {}
    for e in fixed:
        hit = [sum(w for _, _, p, w in switched if e in p[i])
               for i in range(3)]
        for i, j in combinations(range(3), 2):
            if hit[i] and hit[j]:
                flex[(e,i,j)] = hit[i]*hit[j]
    assert bool(flex) != truth

    def rows(lens):
        def total(arcs):
            return sum(lens[e] for e in arcs)
        ds = []
        for _, paths, trip, _ in switched:
            d = tuple(map(total, paths))
            assert arms(d) == tuple(map(total, trip))
            ds.append(d)
        return ds

    lens = {k: 2**k if k in fixed else 0 for k in range(len(edges))}
    ds = rows(lens)
    result = analyze(ds, probs)
    assert result["rectangular"] == truth
    if truth:
        assert all(F(v) == 0 for v in result["covariances"].values())
    else:
        (e, i, j), factor = next(iter(flex.items()))
        values = [F(analyze(rows({**lens,e:x}), probs)["covariances"][str(i)+str(j)])
                  for x in [1,2,3]]
        assert values[2] - 2*values[1] + values[0] == -2*factor
    adjusted = {k: lens[k]*(len(edges)+1) if k in fixed else 1 for k in lens}
    assert analyze(rows(adjusted), probs)["rectangular"] == truth

    if full:
        for m in (1,2,3):
            atoms = {d: sum(w for u,w in zip(ds,probs) if u == d) for d in set(ds)}
            miss = sum((1-p)**m for p in atoms.values())
            errors = F()
            for seq in product(range(len(ds)),repeat=m):
                pts = [arms(ds[k]) for k in seq]
                if (missing_pair(pts) is None) != truth:
                    p = F(1)
                    for k in seq:
                        p *= probs[k]
                    errors += p
            assert errors <= miss
            if not truth:
                for e,i,j in flex:
                    p = [sum(w for _, _, arms_, w in switched if e in arms_[a])
                         for a in (i,j)]
                    assert errors <= sum((1-x)**m for x in p)
    return " ".join([str(int(truth)), *(",".join(map(str, d)) for d in ds)]) + "\n"


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--lean",action="store_true")
    args = cli.parse_args()
    fixtures = "".join(test(edges, len(edges) <= 10) for edges in examples())
    assert {"0","1"} == {r[0] for r in fixtures.splitlines()}
    for bad in ([],[(4,0,1)],[(1,2)]):
        try:
            analyze(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("Malformed metric accepted")
    print("PASS topology by vertex deletion, arm incidence, fixed hybrid lengths, "
          "covariance coefficients and sampling bounds")
    if args.lean:
        root = Path(__file__).resolve().parents[1]
        subprocess.run(["lake","env","lean","-DautoImplicit=false","-DwarningAsError=true",
                        "--run","scripts/TestSmoke.lean"],
                       cwd=root / "lean",input=fixtures,text=True,check=True)


if __name__ == "__main__":
    main()
