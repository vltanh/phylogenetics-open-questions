#!/usr/bin/env python3
"""Independent finite checks against the definition of minimal common ancestor.

These are falsification checks, not substitutes for the universal proofs.
The oracle does not call the obstruction reduction or the dynamic program.
"""
import itertools
import json
from pathlib import Path
from solver import dag_data, minimum_witness, minimum_cover


def overlap(a, b):
    return bool(a & b) and (a | b) != a and (a | b) != b


def overlap_number(clusters):
    family = sorted(set(clusters))
    adjacent = [sum(1 << j for j, b in enumerate(family) if overlap(a, b)) for a in family]
    def expand(candidates, size):
        best = size
        while candidates:
            if size + candidates.bit_count() <= best:
                break
            bit = candidates & -candidates
            candidates ^= bit
            v = bit.bit_length() - 1
            best = max(best, expand(candidates & adjacent[v], size + 1))
        return best
    return expand((1 << len(family)) - 1, 0)


def lcas(data, leaf_set):
    common = [v for v, C in enumerate(data["clusters"]) if leaf_set & ~C == 0]
    return [v for v in common if not any(w != v and (data["reach"][v] >> w) & 1
                                        for w in common)]


def check_graph(vertices, arcs):
    data = dag_data(vertices, arcs)
    omega = overlap_number(data["clusters"])
    oracle = {(v, unique): [] for v in range(len(vertices)) for unique in (False, True)}
    for subset in range(1, 1 << len(data["leaves"])):
        minima = lcas(data, subset)
        for v in minima:
            oracle[v, False].append(subset)
        if len(minima) == 1:
            oracle[minima[0], True].append(subset)
    for (v, unique), witnesses in oracle.items():
        answer = minimum_witness(data, v, unique)
        sizes = sorted({A.bit_count() for A in witnesses})
        assert answer["spectrum"] == sizes, (vertices, arcs, v, unique, sizes, answer)
        assert answer["minimum"] == (min(sizes) if sizes else None)
        if sizes:
            chosen = sum(1 << i for i, leaf in enumerate(data["leaves"])
                         if vertices[leaf] in answer["witness"])
            assert chosen in witnesses and chosen.bit_count() == min(sizes)
        # Every inclusion-minimal witness, not merely minimum-cardinality ones.
        witness_set = set(witnesses)
        for A in witnesses:
            if not any(A ^ (1 << i) in witness_set for i in range(len(data["leaves"]))
                       if (A >> i) & 1):
                assert A.bit_count() <= max(2, omega), (vertices, arcs, v, unique, A, omega)
    return len(oracle)


def sharp(n):
    vertices = ["r"] + [f"c{i}" for i in range(n)] + [f"x{i}" for i in range(n)]
    arcs = [("r", f"c{i}") for i in range(n)]
    arcs += [(f"c{i}", f"x{j}") for i in range(n) for j in range(n) if i != j]
    return vertices, arcs


def main():
    graphs = decisions = 0
    for n in range(1, 6):
        possible = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for pattern in range(1 << len(possible)):
            arcs = [edge for i, edge in enumerate(possible) if (pattern >> i) & 1]
            decisions += check_graph(list(range(n)), arcs)
            graphs += 1
    for n in range(3, 13):
        vertices, arcs = sharp(n)
        data = dag_data(vertices, arcs)
        assert overlap_number(data["clusters"]) == n
        for unique in (False, True):
            answer = minimum_witness(data, 0, unique)
            assert answer["minimum"] == n and answer["spectrum"] == [n]
        decisions += check_graph(vertices, arcs)
        graphs += 1
    # All mask instances with up to three leaves and up to three constraints.
    mask_instances = 0
    for q in range(4):
        for n in range(4):
            for masks in itertools.product(range(1 << q), repeat=n):
                best = None
                for chosen in range(1 << n):
                    covered = 0
                    for i, mask in enumerate(masks):
                        if (chosen >> i) & 1:
                            covered |= mask
                    if covered == (1 << q) - 1:
                        size = chosen.bit_count()
                        best = size if best is None else min(best, size)
                result, _, _ = minimum_cover(masks, q)
                assert result == best
                mask_instances += 1
    report = {"status": "passed", "dag_instances": graphs,
              "vertex_mode_decisions": decisions, "mask_instances": mask_instances,
              "sharp_orders": list(range(3, 13)),
              "scope": "finite executable cross-checks; Lean not compiled"}
    print(json.dumps(report, indent=2))
    Path(__file__).with_name("results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
