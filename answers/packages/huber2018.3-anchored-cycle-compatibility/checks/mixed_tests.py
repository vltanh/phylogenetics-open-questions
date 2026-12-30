"""Compare logical inference with direct restrictions of binary cacti."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
from random import Random
import subprocess
import json

from inference import cycle, cut, deck, encode, decode, legal_five, infer, solve
from solve import score, normalize, solve as anchored, solve_branch_bound
from verify import build_graph, restrict_graph


def partitions(labels):
    if not labels:
        yield ()
        return
    a = labels[0]
    for blocks in partitions(labels[1:]):
        yield ((a,), *blocks)
        for i, block in enumerate(blocks):
            yield (*blocks[:i], (a,*block), *blocks[i+1:])


@cache
def cacti(labels):
    if len(labels) == 1:
        return (("leaf",labels[0]),)
    result = []
    for blocks in partitions(labels):
        if len(blocks) == 1:
            continue
        for children in product(*(cacti(b) for b in blocks)):
            if len(children) == 2:
                result.append(("fork",children))
            for p in permutations(range(len(children))):
                if p[0] < p[-1]:
                    result.append(("cycle", tuple(children[i] for i in p)))
    return tuple(result)


def raw_row(adj, labels, support):
    names = tuple("rho" if i == 0 else i for i in support)
    subgraph = restrict_graph(adj,labels,names)
    leaves = {labels[name]:i for name,i in zip(names,support,strict=True)}
    for u in subgraph.keys() - leaves.keys():
        for v in subgraph[u] - leaves.keys():
            if u > v:
                continue
            reached = {u}
            stack = [u]
            while stack:
                x = stack.pop()
                for z in subgraph[x]:
                    if (x,z) in ((u,v),(v,u)) or z in reached:
                        continue
                    reached.add(z)
                    stack.append(z)
            if v in reached:
                continue
            side = {leaves[x] for x in reached if x in leaves}
            other = set(support)-side
            assert len(side) == len(other) == 2
            left, right = len(reached), len(subgraph)-len(reached)
            assert left in (3,5) and right in (3,5)
            return cut(*sorted(side),*sorted(other),left == 5,right == 5)
    port = {i:next(iter(subgraph[x])) for x,i in leaves.items()}
    assert len(set(port.values())) == 4
    a = support[0]
    b,d = [i for i in support if port[i] in subgraph[port[a]]]
    c, = set(support)-{a,b,d}
    return cycle(a,b,c,d)


def truth(n):
    supports = list(combinations(range(n),4))
    decks = [deck(p) for p in supports]
    trees = cacti(tuple(range(1,n)))
    out = set()
    for tree in trees:
        adj, labels = build_graph(tree)
        code = tuple(qs.index(raw_row(adj,labels,p)) for p,qs in zip(supports,decks,strict=True))
        assert code not in out
        out.add(code)
    return sorted(out)


def codes(values):
    return ",".join("_" if i is None else str(i) for i in values)


def check(n, possibilities, fixtures, rng):
    supports = list(combinations(range(n),4))
    names = list(range(n))
    for p in supports:
        for i in range(15):
            assert encode(decode(p,i,names),dict(enumerate(names))) == (p,i)
    cases = [dict()]
    for j in range(60):
        source = rng.choice(possibilities)
        data = {p:v for p,v in zip(supports,source,strict=True) if rng.random() < j/60}
        if j % 2:
            data[rng.choice(supports)] = rng.randrange(15)
        cases.append(data)
    for fixed in cases:
        matching = [row for row in possibilities
                    if all(fixed.get(p,x) == x for p,x in zip(supports,row,strict=True))]
        result = infer(n,fixed)
        if not matching:
            assert result is None
        else:
            witness,consensus = result
            assert witness in matching
            expected = tuple(next(iter(s)) if len(s) == 1 else None
                             for s in map(set,zip(*matching,strict=True)))
            assert consensus == expected
        if n == 5 and len(fixed) == 4 and len(fixtures) < 8:
            observed = codes(fixed.get(p) for p in supports)
            expected = codes(result[1]) if result else "no"
            mode = "join" if len(fixtures)%2 else "closure"
            fixtures.append(f"{mode}|{observed}|{expected}\n")


def dp_checks(rng):
    fixtures = []
    for n in range(3,7):
        for _ in range(10):
            rows = []
            for p in combinations(range(n),3):
                t = list(p)
                rng.shuffle(t)
                rows.append({"order":["rho",*t],"weight":rng.randrange(5)})
            data = {"taxa":["rho",*range(n)],"anchor":"rho","constraints":rows}
            variables, cs, _ = normalize(data)
            units = [(a,b,c,1,i) for a,b,c,_,i in cs]
            values = [(score(order,cs),score(order,units)) for order in permutations(variables)]
            assert len(values) == factorial(n)
            best,count = max(values)
            for f in (anchored,solve_branch_bound):
                out = f(data)
                assert Fraction(out["retained_weight"]) == best
                assert len(out["satisfied_constraints"]) == count
                assert out["compatible"] == (count == len(cs))
            cells = ",".join(f"{a} {b} {c} {w}" for a,b,c,w,_ in cs)
            fixtures.append(f"dp|{n}|{cells}|{best}\n")
    return fixtures


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--lean",action="store_true")
    args = ap.parse_args()
    rng = Random(171106720)
    fixtures = []
    for n in range(4,7):
        possibilities = truth(n)
        if n == 5:
            assert set(legal_five()) == set(possibilities)
            mixed = possibilities
        check(n,possibilities,fixtures,rng)
    assert any(x.startswith("join") for x in fixtures)
    for row in mixed:
        fixtures.append(f"legal|{codes(row)}|1\n")
        bad = list(row)
        i = rng.randrange(5)
        bad[i] = (bad[i]+1)%15
        fixtures.append(f"legal|{codes(bad)}|{int(tuple(bad) in mixed)}\n")
    sample = json.loads(Path(__file__).with_name("missing.json").read_text())
    out = solve(sample)
    assert out["compatible"] and len(out["forced"]) > len(sample["quarnets"])
    assert solve({"taxa":sample["taxa"],"quarnets":out["completion"]})["forced"] == out["completion"]
    assert not solve({"taxa":list(range(4)),
                      "quarnets":[{"cycle":[0,1,2,3]},{"cycle":[0,2,1,3]}]})["compatible"]
    fixtures.extend(dp_checks(rng))
    print("PASS graph enumeration, mixed closure, table witnesses and weighted optima")
    if args.lean:
        root = Path(__file__).resolve().parents[1]
        subprocess.run(["lake","env","lean","-DautoImplicit=false","-DwarningAsError=true",
                        "--run","scripts/TestSmoke.lean"],cwd=root/"lean",
                       input="".join(fixtures),text=True,check=True)


if __name__ == "__main__":
    main()
