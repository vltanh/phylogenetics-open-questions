"""Decide LCA constraints on trees, bounded networks or a supplied finite family."""
import argparse
import json

from networks import Diagram, incidence, minimum_binary, network, problem
from thresholds import cluster_tree, minimum_height_distances, pair, saturated_distances


def parse(spec):
    if not isinstance(spec, dict):
        raise ValueError("expected an input object")
    leaves = spec.get("leaves")
    if not isinstance(leaves, list) or not leaves or not all(
            isinstance(x, str) and x for x in leaves):
        raise ValueError("leaves must be a nonempty list of nonempty names")
    index = {x: i for i, x in enumerate(leaves)}
    if len(index) != len(leaves):
        raise ValueError("leaf names must be distinct")

    def label(raw):
        if (not isinstance(raw, list) or len(raw) not in (1, 2)
                or any(not isinstance(x, str) or x not in index for x in raw)):
            raise ValueError("a label contains one or two given leaf names")
        return pair(index[raw[0]], index[raw[-1]])

    def arcs(key):
        raw = spec.get(key, [])
        if (not isinstance(raw, list)
                or not all(isinstance(a, list) and len(a) == 2 for a in raw)):
            raise ValueError(f"{key} must contain ordered pairs of labels")
        return frozenset((label(p), label(q)) for p, q in raw)

    return tuple(leaves), tuple(arcs(key) for key in ("R", "S", "comparable"))


def show_network(leaves, g, certificate):
    marks, clusters = certificate

    def names(mask):
        return [x for j, x in enumerate(leaves) if mask & (1 << j)]

    return {"realizable": True, "diagram": g.as_dict(leaves), "lcas": [
        {"label": names(p), "vertex": v, "cluster": names(clusters[v])}
        for p, v in marks.items()
    ]}


def solve(spec, height=None, degree=None, binary=False, family=None, minimize=False):
    leaves, data = parse(spec)
    if sum((height is not None, degree is not None, binary, family is not None, minimize)) > 1:
        raise ValueError("choose a single solver mode")
    if family is not None:
        if not isinstance(family, list):
            raise ValueError("expected an array of diagrams")
        i = problem(len(leaves), *data)
        answer = {"realizable": False}
        for j, entry in enumerate(family):
            g = Diagram.read(entry, leaves)
            cert = incidence(i, g)
            if cert is not None and not answer["realizable"]:
                answer = {**show_network(leaves, g, cert), "family_index": j}
        return answer
    if binary or minimize or degree is not None:
        i = problem(len(leaves), *data)
        g = minimum_binary(i) if minimize else network(i, 2 if binary else degree, binary)
        if g is None:
            return {"realizable": False}
        cert = incidence(i, g)
        if cert is None:
            raise RuntimeError("constructed network failed its incidence test")
        answer = show_network(leaves, g, cert)
        if minimize:
            answer["minimum_vertices"] = g.size
        return answer
    if height is None:
        d = minimum_height_distances(len(leaves), *data)
    else:
        d = saturated_distances(len(leaves), height, *data)
    if d is None:
        return {"realizable": False}
    return {"realizable": True, "height": max(d.values()), "hierarchy": cluster_tree(leaves, d)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--height", type=int, help="bound the maximum rank of a tree")
    modes.add_argument("--branch", type=int, help="bound the outdegree of a rooted network")
    modes.add_argument("--binary", action="store_true", help="require a binary network")
    modes.add_argument("--minimum-binary", action="store_true",
                       help="return a smallest binary network when every pair is mentioned")
    modes.add_argument("--family", type=argparse.FileType("r"),
                       help="search an explicit JSON array of diagrams")
    args = parser.parse_args()
    try:
        with args.instance:
            spec = json.load(args.instance)
        if args.family is not None:
            with args.family:
                family = json.load(args.family)
            if not isinstance(family, list):
                raise ValueError("expected an array of diagrams")
        else:
            family = None
        result = solve(spec, args.height, args.branch, args.binary, family, args.minimum_binary)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
