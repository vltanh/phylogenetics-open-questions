#!/usr/bin/env python3
"""Independent finite checks of the reduction and exact retention algorithm.

These checks supplement the proofs; they do not establish unrestricted
hardness, statistical calibration, or successful Lean compilation.
"""

import importlib.util
import itertools
import json
import random
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("retain", ROOT / "algorithm" / "retain.py")
retain = importlib.util.module_from_spec(spec)
spec.loader.exec_module(retain)


def graph_acyclic(edges, vertices=()):
    """Independent depth-first recursion-stack check on actual network nodes."""
    nodes = set(vertices) | {v for e in edges for v in e}
    adjacency = {v: [] for v in nodes}
    for u, v in edges:
        adjacency[u].append(v)
    colors = dict.fromkeys(nodes, 0)

    def visit(u):
        if colors[u] == 1:
            return False
        if colors[u] == 2:
            return True
        colors[u] = 1
        if any(not visit(v) for v in adjacency[u]):
            return False
        colors[u] = 2
        return True

    return all(visit(u) for u in nodes)


def binary_backbone(n, arcs, outgoing_first=False):
    """Binary scaffold; each mobile x_i is paired with a permanent anchor a_i.

    Distinct inbound ports precede all distinct outbound ports on every x_i stem.
    There are exactly two new port vertices per candidate, hence linear size.
    """
    assert n >= 2
    edges = []

    def skeleton(indices, name="r"):
        if len(indices) == 1:
            i = indices[0]
            edges.append((name, f"a{i}"))
            chain = [name]
            incoming = [f"h{e}" for e, (_, j) in enumerate(arcs) if j == i]
            outgoing = [f"t{e}" for e, (j, _) in enumerate(arcs) if j == i]
            chain += outgoing + incoming if outgoing_first else incoming + outgoing
            chain += [f"x{i}"]
            edges.extend(zip(chain, chain[1:]))
            return
        left, right = name + "L", name + "R"
        edges.extend(((name, left), (name, right)))
        skeleton(indices[:1], left)
        skeleton(indices[1:], right)

    skeleton(list(range(n)))
    proposals = [{"tail": f"t{e}", "head": f"h{e}", "weight": 1,
                  "id": f"{i}->{j}"} for e, (i, j) in enumerate(arcs)]
    return edges, proposals


def check_binary_degrees(edges, proposals, chosen):
    union = list(edges) + [(proposals[e]["tail"], proposals[e]["head"]) for e in chosen]
    vertices = {v for edge in union for v in edge}
    indegree, outdegree = dict.fromkeys(vertices, 0), dict.fromkeys(vertices, 0)
    for u, v in union:
        outdegree[u] += 1
        indegree[v] += 1
    for v in vertices:
        degree = indegree[v], outdegree[v]
        if degree == (1, 1):  # unselected attachment ports are suppressed
            continue
        assert degree in ((0, 2), (1, 0), (1, 2), (2, 1)), (v, degree)
    assert len(union) == len(set(union))


def exhaustive_reduction():
    cases = 0
    for n in range(2, 5):
        arcs = list(itertools.permutations(range(n), 2))
        backbone, proposals = binary_backbone(n, arcs)
        interaction = retain.interaction_graph(backbone, proposals)
        expected = [{f for f, (u, _) in enumerate(arcs) if v == u} for _, v in arcs]
        assert interaction == expected
        free_backbone, free_proposals = binary_backbone(n, arcs, outgoing_first=True)
        assert not any(retain.interaction_graph(free_backbone, free_proposals))
        assert graph_acyclic(free_backbone + [(p["tail"], p["head"]) for p in free_proposals])
        check_binary_degrees(free_backbone, free_proposals, range(len(arcs)))
        for e in range(len(arcs)):
            assert graph_acyclic(backbone + [(proposals[e]["tail"], proposals[e]["head"])])
        for mask in range(1 << len(arcs)):
            selected = {e for e in range(len(arcs)) if mask & (1 << e)}
            original = graph_acyclic([arcs[e] for e in selected], range(n))
            augmented = graph_acyclic(backbone + [
                (proposals[e]["tail"], proposals[e]["head"]) for e in selected])
            assert original == augmented == retain.is_acyclic(interaction, selected)
            check_binary_degrees(backbone, proposals, selected)
            cases += 1
    return cases


def brute_weight(adjacency, weights):
    n = len(weights)
    best = Fraction(0)
    for mask in range(1 << n):
        selected = {e for e in range(n) if mask & (1 << e)}
        actual_edges = [(u, v) for u in selected for v in adjacency[u] if v in selected]
        if graph_acyclic(actual_edges, selected):
            best = max(best, sum((weights[e] for e in selected), Fraction(0)))
    return best


def generic_and_solver_checks():
    rng = random.Random(20261129)
    subsets, solver_cases = 0, 0
    for _ in range(75):
        n = rng.randrange(3, 14)
        backbone = [(rng.randrange(v), v) for v in range(1, n)]
        pairs = list(itertools.permutations(range(n), 2))
        rng.shuffle(pairs)
        m = rng.randrange(1, min(9, len(pairs)) + 1)
        proposals = [{"tail": u, "head": v, "weight": rng.randrange(0, 15)}
                     for u, v in pairs[:m]]
        interaction = retain.interaction_graph(backbone, proposals)
        for mask in range(1 << m):
            selected = {e for e in range(m) if mask & (1 << e)}
            union = backbone + [(proposals[e]["tail"], proposals[e]["head"])
                                for e in selected]
            assert graph_acyclic(union) == retain.is_acyclic(interaction, selected)
            subsets += 1
        weights = [Fraction(p["weight"], rng.randrange(1, 5)) for p in proposals]
        selected, value, _ = retain.maximum_retention(interaction, weights)
        assert retain.is_acyclic(interaction, selected)
        assert value == sum((weights[e] for e in selected), Fraction(0))
        assert value == brute_weight(interaction, weights)
        solver_cases += 1
    return subsets, solver_cases


def counterexample():
    backbone, proposals = binary_backbone(3, [(0, 1), (1, 2), (2, 0)])
    for p, weight in zip(proposals, [7, 4, 6]):
        p["weight"] = weight
    document = {"backbone": backbone, "proposals": proposals}
    result = retain.solve_document(document)
    assert result["retained_weight"] == "13"
    assert result["discarded"] == ["1->2"]
    assert result["individually_invalid"] == []
    assert all(graph_acyclic(backbone + [(proposals[e]["tail"], proposals[e]["head"])
                                       for e in selected])
               for selected in itertools.combinations(range(3), 2))
    return document, result


def main():
    reduction_cases = exhaustive_reduction()
    generic_subsets, solver_cases = generic_and_solver_checks()
    document, result = counterexample()
    report = {"reduction_subsets": reduction_cases,
              "generic_backbone_subsets": generic_subsets,
              "weighted_solver_instances": solver_cases,
              "three_cycle_result": result,
              "lean_compiled": False}
    print(json.dumps(report, indent=2))
    if "--write-example" in __import__("sys").argv:
        (ROOT / "algorithm" / "example.json").write_text(json.dumps(document, indent=2) + "\n")
        (ROOT / "checks" / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
