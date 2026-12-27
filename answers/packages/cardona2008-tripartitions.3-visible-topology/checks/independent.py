"""Compare the quotient with explicit enumeration of directed paths."""

from collections import Counter
from random import Random

from verify import verify


def paths_from(children, vertex):
    yield (vertex,)
    for child in children[vertex]:
        for path in paths_from(children, child):
            yield (vertex, *path)


def check_paths(vertices, arcs, root, labels):
    children = {v: set() for v in vertices}
    for parent, child in arcs:
        children[parent].add(child)
    all_root_paths = tuple(paths_from(children, root))
    profiles = {}
    for vertex in vertices:
        reachable = frozenset(path[-1] for path in paths_from(children, vertex)
                              if path[-1] in labels)
        mandatory = frozenset(leaf for leaf in labels
                              if all(vertex in path for path in all_root_paths if path[-1] == leaf))
        profiles[vertex] = (reachable, mandatory)
    expected = Counter(profiles[child] for _, child in arcs)
    checked, actual, *_ = verify(vertices, arcs, root, labels)
    assert profiles == actual
    assert expected == checked
    return expected


def check_renamed_graphs():
    random = Random(1265)
    for _ in range(80):
        vertices = tuple(range(random.randrange(3, 10)))
        arcs = {(random.choice(vertices[:v]), v) for v in vertices[1:]}
        arcs |= {(u, v) for v in vertices for u in vertices[:v] if random.randrange(4) == 0}
        labels = set(vertices) - {parent for parent, _ in arcs}
        keys = {v: v if v in labels else f"internal-{v}" for v in vertices}
        renamed = {(keys[u], keys[v]) for u, v in arcs}
        left = check_paths(vertices, arcs, 0, labels)
        right = check_paths(tuple(keys.values()), renamed, keys[0], labels)
        assert left == right


def check_root_profile_and_subdivisions():
    labels = {"a", "b"}
    arcs = {("r", "a"), ("r", "b")}
    plain = check_paths(("r", "a", "b"), arcs, "r", labels)
    one_stem = check_paths(("s", "r", "a", "b"), arcs | {("s", "r")}, "s", labels)
    two_stems = check_paths(("t", "s", "r", "a", "b"), arcs | {("t", "s"), ("s", "r")},
                            "t", labels)
    root_key = (frozenset(labels), frozenset(labels))
    assert plain[root_key] == 0
    assert one_stem[root_key] == 1
    assert two_stems[root_key] == 2
    assert set(one_stem) == set(two_stems)
    assert one_stem != two_stems
    assert not check_paths(("a",), set(), "a", {"a"})


if __name__ == "__main__":
    check_renamed_graphs()
    check_root_profile_and_subdivisions()
    print("Explicit path enumeration agrees with the tripartitions, including the root flag cases")
