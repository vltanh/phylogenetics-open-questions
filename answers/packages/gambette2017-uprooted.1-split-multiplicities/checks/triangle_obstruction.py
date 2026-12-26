"""Exhaust all connected bipartitions of two explicit triangle-allowed cacti.

This is a checked scope obstruction, not a Lean theorem or a claim of priority.
"""
from collections import Counter
from pathlib import Path
import argparse
import json


LABELS = tuple(x for i in range(1, 4) for x in (f"x{i}", f"y{i}"))


def edge(a, b):
    return tuple(sorted((a, b)))


def graphs():
    shared = set()
    for i in range(1, 4):
        a, b, c, x, y = (f"{letter}{i}" for letter in "abcxy")
        shared.update({edge(a, b), edge(b, c), edge(c, a), edge(b, x), edge(c, y)})
    return {
        "A": shared | {edge("v", f"a{i}") for i in range(1, 4)},
        "B": shared | {edge("a1", "a2"), edge("a2", "a3"), edge("a3", "a1")},
    }


def connected(vertices, adjacency):
    if not vertices:
        return False
    todo = [next(iter(vertices))]
    reached = set(todo)
    while todo:
        v = todo.pop()
        for w in adjacency[v] & vertices - reached:
            reached.add(w)
            todo.append(w)
    return reached == vertices


def inspect(edges):
    vertices = set().union(*(set(e) for e in edges))
    adjacency = {v: set() for v in vertices}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    assert connected(vertices, adjacency)
    assert {v for v in vertices if len(adjacency[v]) == 1} == set(LABELS)
    assert all(len(adjacency[v]) >= 3 for v in vertices - set(LABELS))
    others = sorted(vertices - {LABELS[0]})
    profile, bonds = Counter(), []
    for mask in range(1 << len(others)):
        shore = {LABELS[0]} | {v for i, v in enumerate(others) if mask & (1 << i)}
        complement = vertices - shore
        # In a connected graph, exactly these bipartitions define bonds.
        if not connected(shore, adjacency) or not connected(complement, adjacency):
            continue
        label_shore = [x for x in LABELS if x in shore]
        assert 0 < len(label_shore) < len(LABELS)
        cut = sorted(e for e in edges if (e[0] in shore) != (e[1] in shore))
        profile[",".join(label_shore)] += 1
        bonds.append({"shore": label_shore, "edges": cut})
    return {"vertices": sorted(vertices), "edges": sorted(edges),
            "cycle_rank": len(edges) - len(vertices) + 1,
            "profile": dict(sorted(profile.items())), "bonds": bonds}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = {name: inspect(edges) for name, edges in graphs().items()}
    assert data["A"]["profile"] == data["B"]["profile"]
    assert len(data["A"]["profile"]) == 9
    assert set(data["A"]["profile"].values()) == {2}
    assert len(data["A"]["bonds"]) == len(data["B"]["bonds"]) == 18
    assert data["A"]["cycle_rank"] == 3 and data["B"]["cycle_rank"] == 4
    target = Path(__file__).with_name("triangle-counterexample.json")
    text = json.dumps(data, indent=2) + "\n"
    if args.write:
        target.write_text(text)
    else:
        assert json.loads(target.read_text()) == json.loads(text)
    print(json.dumps({"taxa": 6, "bonds_each": 18, "splits_each": 9,
                      "multiplicity_of_every_split": 2,
                      "cycle_ranks": [3, 4], "same_multiset": True}, indent=2))


if __name__ == "__main__":
    main()
