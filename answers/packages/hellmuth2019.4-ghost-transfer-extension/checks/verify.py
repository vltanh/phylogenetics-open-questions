"""Independent graph/position/time checks over small exhaustive and larger examples."""
from __future__ import annotations

import itertools
import json
import random
from pathlib import Path

from construct import construct, observed, validate


def shapes(n):
    if n == 1:
        return [None]
    return [(a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n - k)]


def encode(shape, event_choices, labels):
    p, ev, species, transfer = [], [], [], []
    choices, names = iter(event_choices), iter(labels)
    def rec(tree, parent=-1, crossed=False):
        v = len(p)
        p.append(parent); ev.append(""); species.append(None); transfer.append(crossed)
        if tree is None:
            ev[v], species[v] = "L", next(names)
        else:
            choice = next(choices)
            ev[v] = "H" if choice in ("HL", "HR") else choice
            for j, child in enumerate(tree):
                rec(child, v, choice == ("HL" if j == 0 else "HR"))
        return v
    rec(shape)
    return dict(parent=p, event=ev, species=species, transfer=transfer)


def main():
    counts = dict(candidate_inputs=0, observed_inputs=0, nonbinary_inputs=0,
                  graphs_with_parallel_arcs=0, max_vertices=0, max_arcs=0)
    for n in range(2, 5):
        for shape in shapes(n):
            for choices in itertools.product(("S", "D", "HL", "HR"), repeat=n - 1):
                if not any(x.startswith("H") for x in choices):
                    continue
                for labels in itertools.product(range(min(n, 3)), repeat=n):
                    if len(set(labels)) < 2:
                        continue
                    data = encode(shape, choices, labels)
                    counts["candidate_inputs"] += 1
                    if not observed(data):
                        continue
                    stats = validate(data)
                    counts["observed_inputs"] += 1
                    counts["graphs_with_parallel_arcs"] += bool(stats["parallel_arcs"])
                    counts["max_vertices"] = max(counts["max_vertices"], stats["vertices"])
                    counts["max_arcs"] = max(counts["max_arcs"], stats["arcs"])
    # Nonbinary trees; arbitrary transfer subsets, duplicate and distinct labels.
    rng = random.Random(201904)
    for n in range(3, 34):
        for _ in range(5):
            p, ev, species, tr = [-1], ["H"], [None], [False]
            leaves = []
            for j in range(n):
                parent = 0 if j < 3 or rng.random() < .45 else rng.choice([v for v in range(len(p)) if ev[v] != "L"])
                u = len(p)
                p.append(parent); ev.append("D"); species.append(None); tr.append(parent == 0 and j % 2 == 1)
                for _ in range(2 + (j % 3 == 0)):
                    v = len(p)
                    p.append(u); ev.append("L"); species.append(len(leaves)); tr.append(False)
                    leaves.append(v)
            data = dict(parent=p,event=ev,species=species,transfer=tr)
            if not observed(data):
                continue
            stats = validate(data)
            counts["nonbinary_inputs"] += 1
            counts["max_vertices"] = max(counts["max_vertices"], stats["vertices"])
            counts["max_arcs"] = max(counts["max_arcs"], stats["arcs"])
    # One original HGT event already demonstrates why parallel arcs are retained.
    example = encode((None, None), ("HR",), (0, 1))
    Path(__file__).with_name("example.json").write_text(json.dumps(example, indent=2)+"\n")
    stats = validate(example)
    counts["example"] = stats
    print(json.dumps(counts, indent=2))
    Path(__file__).with_name("verification.json").write_text(json.dumps(counts, indent=2)+"\n")


if __name__ == "__main__":
    main()
