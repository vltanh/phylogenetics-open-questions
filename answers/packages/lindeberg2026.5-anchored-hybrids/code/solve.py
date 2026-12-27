"""Emit the anchored LCA relation, or construct an optimal network for a small instance."""
import argparse
import json

from anchored import anchored_network
from coloring import encode_graph, optimize_graph
from conflicts import solve_partial


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    parser.add_argument("--encode-only", action="store_true",
                        help="reduce a graph to LCA constraints without solving it")
    parser.add_argument("--per-block", action="store_true",
                        help="minimize the maximum block cost for partial memberships")
    args = parser.parse_args()
    with args.instance:
        spec = json.load(args.instance)
    if args.per_block and "required" not in spec:
        parser.error("--per-block expects partial membership data")
    if "vertices" in spec:
        solve = encode_graph if args.encode_only else optimize_graph
        result = solve(spec["vertices"], spec["edges"])
    elif args.encode_only:
        parser.error("--encode-only expects a graph")
    elif "required" in spec:
        result = solve_partial(spec["rows"], spec["required"], spec["excluded"],
                               per_block=args.per_block)
    else:
        result = anchored_network(spec["parents"], spec["leaf_rows"])
    print(json.dumps(result, indent=2))
