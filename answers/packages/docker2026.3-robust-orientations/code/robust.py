"""Test acyclicity after simultaneous reversals of a prescribed size."""

import argparse
import json
from collections import defaultdict
from pathlib import Path


def closes(adj, first, last, omit, backward, forward):
    """Search for a walk from first to last without the closing edge."""
    if min(backward, forward) < 0:
        return False
    track_reverse = backward <= forward
    tracked, cost = sorted((backward, forward))
    buckets = [[] for _ in range(cost + 1)]
    buckets[0].append((first, 0))
    seen = set()
    for spent, frontier in enumerate(buckets):
        while frontier:
            state = frontier.pop()
            if state in seen:
                continue
            seen.add(state)
            vertex, used = state
            if vertex == last:
                return True
            for nxt, edge, reverse in adj[vertex]:
                if edge == omit:
                    continue
                if reverse == track_reverse:
                    if used < tracked:
                        frontier.append((nxt, used + 1))
                elif spent < cost:
                    buckets[spent + 1].append((nxt, used))
    return False


def robust(arcs, q, exact=True):
    """Return whether every eligible reversal set leaves an acyclic orientation."""
    if q < 0:
        raise ValueError("the reversal budget must be nonnegative")
    m = len(arcs)
    if exact and q > m:
        return True
    backward = min(q, m)
    forward = m - q if exact else m
    adj = defaultdict(list)
    for e, (x, y) in enumerate(arcs):
        adj[x].append((y, e, False))
        adj[y].append((x, e, True))
    for e, (x, y) in enumerate(arcs):
        if closes(adj, y, x, e, backward, forward - 1):
            return False
        if closes(adj, x, y, e, backward - 1, forward):
            return False
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "arcs", type=Path, help="JSON list of ordered pairs [tail, head]"
    )
    parser.add_argument("q", type=int, help="number of distinct edges to reverse")
    parser.add_argument("--at-most", action="store_true")
    args = parser.parse_args()
    print(
        json.dumps(
            robust(json.loads(args.arcs.read_text()), args.q, exact=not args.at_most)
        )
    )
