"""Read one embedded COOP candidate and its ordered metric as JSON."""

import argparse
from heapq import heappop, heappush
import json
from pathlib import Path

from decision import coefficients, minimum, rational, rational_matrix
from maps import adjacency, connected, edges_to_darts, faces, rotations


def check_distances(graph, weights, labels, d):
    for i, source in enumerate(labels):
        todo = [(0, source)]
        done = {}
        while todo:
            value, v = heappop(todo)
            if v in done:
                continue
            done[v] = value
            for u, e in graph[v]:
                if u not in done:
                    heappush(todo, (value + weights[e], u))
        if tuple(done[t] for t in labels) != d[i]:
            raise ValueError("The ordered terminal distances differ from the input")


def check_order(order, labels):
    i = order.index(labels[0])
    row = order[i:] + order[:i]
    return row == labels or row[1:] == labels[:0:-1]


def checked_faces(d, edges, rotation, labels, strict=False):
    """Reject invalid lengths, rotations, terminal placements and distances."""
    if not edges or len(labels) != len(d) or len(labels) < 2:
        raise ValueError("Use one labelled leaf per taxon and at least two taxa")
    if any(len(row) != 3 for row in edges):
        raise ValueError("Each edge needs endpoints and a length")
    graph = [(a, b) for a, b, _ in edges]
    flat = edges_to_darts(graph)
    if any(type(a) is not int or not 0 <= a < len(rotation) for a in flat):
        raise ValueError("Number vertices from zero in rotation order")
    if any(type(dart) is not int for row in rotation for dart in row):
        raise ValueError("Use integer darts")
    weights = [rational(w) for _, _, w in edges]
    if any(w < 0 or (strict and not w) for w in weights):
        raise ValueError("An edge length violates the selected convention")
    leaves = {v for v, row in enumerate(rotation) if len(row) == 1}
    if any(type(v) is not int for v in labels) or set(labels) != leaves or len(labels) != len(leaves):
        raise ValueError("Taxa must label the leaves bijectively")
    sigma = rotations(flat, rotation)
    inv = [d ^ 1 for d in range(len(flat))]
    if not connected(sigma, inv):
        raise ValueError("The candidate is disconnected")
    regions = tuple(faces(sigma, inv))
    if len(rotation) - len(graph) + len(regions) != 2:
        raise ValueError("The rotation system is not spherical")
    orders = [[flat[d] for d in row if flat[d] in leaves] for row in regions]
    if not any(len(order) == len(labels) and check_order(order, list(labels)) for order in orders):
        raise ValueError("No face has the ordered leaves on its boundary")
    check_distances(adjacency(graph, len(rotation)), weights, labels, d)
    return len(regions) - 1


def verify(document, strict=False):
    d = rational_matrix(document["matrix"])
    coefficients(d)
    f = checked_faces(d, document["edges"], document["rotation"], document["leaves"], strict)
    better = minimum(d, f - 1) if f else None
    return {"faces": f, "minimum": f if better is None else better,
            "optimal": better is None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--strict", action="store_true", help="require strictly positive lengths")
    args = parser.parse_args()
    try:
        result = verify(json.loads(args.file.read_text()), args.strict)
    except (ValueError, ZeroDivisionError, KeyError, TypeError, OSError) as e:
        parser.error(str(e))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
