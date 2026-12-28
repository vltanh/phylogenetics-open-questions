"""Compare decisions against a leaf-to-root oracle and inspect the resulting graphs."""
from __future__ import annotations

from collections import Counter
import itertools
import json
from pathlib import Path
import random

from construct import construct, export, observed, validate


HERE = Path(__file__).resolve().parent


def shapes(n):
    if n == 1:
        return [None]
    return [(a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n - k)]


def encode(shape, event_choices, labels):
    p, ev, species, transfer = [], [], [], []
    choices, names = iter(event_choices), iter(labels)

    def rec(tree, parent=-1, crossed=False):
        v = len(p)
        p.append(parent)
        transfer.append(crossed)
        if tree is None:
            ev.append("L")
            species.append(next(names))
        else:
            choice = next(choices)
            ev.append("H" if choice in ("HL", "HR") else choice)
            species.append(None)
            for j, child in enumerate(tree):
                rec(child, v, choice == ("HL" if j == 0 else "HR"))

    rec(shape)
    return dict(parent=p, event=ev, species=species, transfer=transfer)


def oracle(data):
    p, ev, species, tr = (data[k] for k in ("parent", "event", "species", "transfer"))
    sets = [set() for _ in p]
    for leaf, e in enumerate(ev):
        if e == "L":
            v = leaf
            while True:
                sets[v].add(species[leaf])
                if p[v] < 0 or tr[v]:
                    break
                v = p[v]
    safe, diverse, obs = True, True, any(tr)
    for v, e in enumerate(ev):
        if tr[v]:
            if sets[v] & sets[p[v]]:
                obs = False
                if e == "L":
                    safe = False
        if e == "S":
            diverse &= len(sets[v]) >= 2
            children = [sets[i] for i, u in enumerate(p) if u == v]
            obs &= any(not (x & y) for x, y in itertools.combinations(children, 2))
    return safe, diverse, obs


def rejected(data, model="auto"):
    try:
        construct(data, model)
    except ValueError:
        return
    raise AssertionError((data, model))


def exercise(data, counts):
    safe, diverse, obs = oracle(data)
    assert observed(data) == obs
    counts["inputs"] += 1
    if not safe:
        counts["leaf_conflict"] += 1
        rejected(data)
        rejected(data, "terminal")
        rejected(data, "paired")
        return
    if not any(data["transfer"]):
        counts["without_transfer"] += 1
    automatic = construct(data, "auto")
    assert automatic["model"] == ("terminal" if diverse else "paired")
    validate(data, automatic)
    counts["paired"] += 1
    if diverse:
        counts["terminal"] += 1
        validate(data, construct(data, "paired"))
    else:
        rejected(data, "terminal")
    if obs:
        counts["ghost"] += 1
        stats = validate(data, construct(data, "ghost"))
        counts["ghost_with_parallel_arcs"] += int(stats["parallel_arcs"] > 0)
    else:
        rejected(data, "ghost")


def multifurcations():
    rng = random.Random(201904)
    for n in range(3, 34):
        for k in range(5):
            p, ev, species, tr = [-1], ["H"], [None], [False]
            internal = [0]
            for j in range(n):
                parent = 0 if j < 3 or rng.random() < .45 else rng.choice(internal)
                u = len(p)
                internal.append(u)
                p.append(parent)
                ev.append(rng.choice(("D", "S")))
                species.append(None)
                tr.append(parent == 0 and j % 2 == 1)
                for i in range(2 + (j % 3 == 0)):
                    p.append(u)
                    ev.append("L")
                    label = len(p) if k % 2 else (j + i) % 4
                    species.append(label)
                    tr.append(False)
            yield dict(parent=p, event=ev, species=species, transfer=tr)


def grid(n):
    p, ev, species, tr = [-1], ["H"], [None], [False]
    for b, i, j in itertools.product(range(2), range(n), range(n)):
        u = len(p)
        p.extend([0, u, u])
        ev.extend(["S", "L", "L"])
        species.extend([None, f"{b}a{i}", f"{b}c{j}"])
        tr.extend([bool(b), False, False])
    return dict(parent=p, event=ev, species=species, transfer=tr)


def sharpness(n):
    data = grid(n)
    assert oracle(data) == (True, True, True)
    r = construct(data, "terminal")
    stats = validate(data, r)
    assert (stats["hybrids"], stats["excess"]) == (4*n, 4*n*(n-1))
    cherries = {v: c for v, c in r["support"].items() if data["event"][v] == "S"}
    for s in r["labels"]:
        row = [c for c in cherries.values() if s in c]
        assert len(row) == n and all(a & b == {s} for a, b in itertools.combinations(row, 2))
    return stats


def edge_cases():
    cherry = (None, None)
    unsafe = encode((cherry, None), ("HR", "S"), ("a", "b", "a"))
    rejected(unsafe)
    shared = encode((None, cherry), ("HR", "S"), ("a", "a", "b"))
    assert oracle(shared) == (True, True, False)
    validate(shared, construct(shared, "terminal"))
    same = encode((cherry, None), ("D", "S"), (1, 1, 2))
    assert oracle(same) == (True, False, False)
    rejected(same, "terminal")
    validate(same, construct(same, "paired"))
    nested = encode(((None, cherry), None), ("D", "D", "D"), (1, 1, 1, 2))
    placement = construct(nested, "terminal")["placement"]
    assert placement[1] == placement[3] and placement[1][0] == "arc"

    colliding = dict(parent=[-1, 0, 0, 0, 0, 2, 2], event=["H", "L", "D", "L", "L", "L", "L"],
                     species=[None, "a", None, "b", "b", "a", "a"],
                     transfer=[False, False, True, True, True, False, False])
    assert oracle(colliding) == (True, True, False)
    witness = construct(colliding, "terminal")
    assert validate(colliding, witness)["excess"] == 2
    assert len(set(witness["landing"].values())) == 3
    witness["landing"][2] = witness["placement"][0][1]
    try:
        validate(colliding, witness)
    except AssertionError:
        pass
    else:
        raise AssertionError("The checker accepted a landing on the donor arc")

    poly = dict(parent=[-1, 0, 0, 0, 1, 1, 2, 2, 3, 3],
                event=["S", "D", "D", "D"] + ["L"] * 6,
                species=[None]*4 + ["a", "b", "a", "c", "b", "c"],
                transfer=[False]*10)
    assert oracle(poly) == (True, True, False)
    validate(poly, construct(poly, "terminal"))
    root_last = dict(parent=[2, 2, -1], event=["L", "L", "H"], species=["a", 3, None],
                     transfer=[True, False, False])
    for model in ("terminal", "ghost", "paired"):
        validate(root_last, construct(root_last, model))
    for change in ({"transfer": [False] * 3}, {"event": ["L", "L", "D"]},
                   {"transfer": [True, True, False]}, {"parent": [-1, 2, -1]},
                   {"parent": [1, 0, -1]}, {"species": [None, 1, None]},
                   {"species": [0, 0, None]}, {"transfer": [1, 0, 0]},
                   {"event": ["S"]}, {"parent": [1, 2, -1]}):
        rejected({**root_last, **change})


def run():
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    edge_cases()
    binary, larger = Counter(), Counter()
    for n in range(2, 5):
        for shape in shapes(n):
            for choices in itertools.product(("S", "D", "HL", "HR"), repeat=n - 1):
                for labels in itertools.product(range(min(n, 3)), repeat=n):
                    if len(set(labels)) >= 2:
                        exercise(encode(shape, choices, labels), binary)
    for data in multifurcations():
        exercise(data, larger)
    return dict(binary=binary, multifurcations=larger,
                grids={str(n): sharpness(n) for n in (2, 3, 5, 8)})


def main():
    example = json.loads((HERE / "example.json").read_text())
    network = json.loads((HERE / "example-network.json").read_text())
    assert json.loads(json.dumps(export(example))) == network
    results = run()
    assert results == json.loads((HERE / "verification.json").read_text())
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
