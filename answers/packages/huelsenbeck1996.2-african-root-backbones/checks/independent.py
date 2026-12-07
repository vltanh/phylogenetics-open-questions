"""Compare generated Newick splits against an independent unrooted graph oracle."""

from collections import defaultdict, deque
from functools import reduce
from itertools import combinations, takewhile
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from backbones import backbone_newicks
from verify import parse_unrooted


def edge_sides(graph, leaves, keep):
    wanted = frozenset(leaves & keep)
    for source, neighbors in graph.items():
        for sink in neighbors:
            if source > sink:
                continue
            seen = {sink, source}
            pending = [source]
            side = {source}
            for vertex in pending:
                for neighbor in graph[vertex] - seen:
                    seen.add(neighbor)
                    pending.append(neighbor)
                    side.add(neighbor)
            selected = frozenset(side & wanted)
            if 1 < len(selected) < len(wanted) - 1:
                yield frozenset((selected, wanted - selected))


def root_paths(graph, outgroup):
    parent = {outgroup: None}
    paths = {}
    pending = deque([next(iter(graph[outgroup]))])
    paths[pending[0]] = ()
    parent[pending[0]] = outgroup
    while pending:
        vertex = pending.popleft()
        for neighbor in graph[vertex] - parent.keys():
            parent[neighbor] = vertex
            paths[neighbor] = (*paths[vertex], neighbor)
            pending.append(neighbor)
    return paths


def common_prefix(first, second):
    return tuple(x for x, _ in takewhile(lambda pair: pair[0] == pair[1], zip(first, second)))


def check_root_positions():
    labels = {"A.1", "B-1", "C_1", "D", "E", "F"}
    graph = defaultdict(set)
    for a, b in [
        ("v0", "A.1"), ("v0", "B-1"), ("v0", "v1"), ("v1", "C_1"),
        ("v1", "v2"), ("v2", "D"), ("v2", "v3"), ("v3", "E"), ("v3", "F"),
    ]:
        graph[a].add(b)
        graph[b].add(a)
    for outgroup in sorted(labels):
        ingroup = labels - {outgroup}
        paths = root_paths(graph, outgroup)
        for size in range(1, len(ingroup) + 1):
            for target in combinations(sorted(ingroup), size):
                other = tuple(sorted(ingroup - set(target)))
                mrca_depth = len(reduce(common_prefix, (paths[t] for t in target)))
                for d in range(len(other) + 2):
                    found = False
                    for _, backbone in backbone_newicks(outgroup, target, other, d):
                        if backbone is None:
                            found = True
                        else:
                            keep, required = parse_unrooted(backbone)
                            found |= required.issubset(set(edge_sides(graph, labels, keep)))
                    assert found == (mrca_depth >= d)


if __name__ == "__main__":
    check_root_positions()
    print("Independent outgroup paths and edge-deletion split checks passed")
