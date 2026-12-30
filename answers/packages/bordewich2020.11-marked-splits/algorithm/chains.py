"""Generate reduced four-tree instances and expand their anchored solutions."""

from dataclasses import dataclass
from itertools import combinations

from graphs import Taxa, Tree, Witness, fresh, profile, require, restricted
from markers import maps


def cherries(root, taxa, tree):
    _, children = maps(root, tree)
    return {tuple(sorted(cs)) for cs in children.values() if len(cs) == 2 and cs <= taxa}


def cherry_reduction(root, taxa, trees):
    taxa, trees = frozenset(taxa), tuple(map(frozenset, trees))
    history = []
    while common := set.intersection(*(cherries(root, taxa, t) for t in trees)):
        a, b = min(common)
        history.append((a, b))
        taxa = taxa - {b}
        trees = restricted(root, trees, taxa)
    return taxa, trees, tuple(history)


def strict_chains(root, taxa, trees):
    """Return top-to-bottom paths, including isolated taxa, after common cherry reduction."""
    parent = [{v: u for u, v in t} for t in trees]
    below, above = {}, {}
    for x in sorted(taxa):
        for y in sorted(taxa - {x}):
            if all((ps[x], ps[y]) in tree for ps, tree in zip(parent, trees)):
                require(x not in below and y not in above, "common cherry not reduced")
                below[x], above[y] = y, x
    answer = []
    for x in sorted(taxa - above.keys()):
        chain = [x]
        while chain[-1] in below:
            chain.append(below[chain[-1]])
        answer.append(tuple(chain))
    require(sum(map(len, answer)) == len(taxa), "strict cycle")
    for ps in parent:
        forks = [ps[x] for seq in answer if len(seq) > 1 for x in seq]
        require(len(forks) == len(set(forks)), "overlap of strict chain parents")
    return tuple(answer)


def add_cherry(witness, a, b):
    root, taxa = witness.root, witness.taxa
    parents = maps(root, witness.edges)[0]
    require(a in taxa and b not in parents, "invalid cherry")
    internal = next(fresh(set(parents) | {b}, "@fork"))

    def attach(path):
        top = {(u, internal if v == a else v) for u, v in path}
        return frozenset(top | {(internal, a), (internal, b)})

    result = Witness(root, taxa | {b}, attach(witness.edges), tuple(map(attach, witness.images)))
    return result.check(limit=witness.rank)


def avoid_names(witness, forbidden):
    """Free the names of temporarily absent tips before undoing any reductions."""
    root = witness.root
    nodes = set(maps(root, witness.edges)[0])
    labels = fresh(set(nodes) | set(forbidden), "@expand")
    mapping = {v: next(labels) for v in sorted((nodes & forbidden) - witness.taxa - {root})}

    def change(edges):
        return frozenset((mapping.get(u, u), mapping.get(v, v)) for u, v in edges)

    return Witness(root, witness.taxa, change(witness.edges), tuple(map(change, witness.images)))


def expand_chain(witness, sequence, reserved=()):
    a, *others = sequence
    require(a in witness.taxa and others, "empty chain anchor")
    parents, children = maps(witness.root, witness.edges)
    require(len(parents[a]) == 1, "anchor with distinct parents")
    (p,) = parents[a]
    require(len(children[p]) == 2, "anchor parent is not binary")
    (y,) = children[p] - {a}
    require(all((p, y) in t and (p, a) in t for t in witness.images), "unshared anchor")
    require(not set(others) & parents.keys(), "occupied name")
    labels = fresh(set(parents) | set(sequence) | set(reserved), "@chain")
    series = [p] + [next(labels) for _ in others] + [y]
    arcs = set(zip(series, series[1:])) | set(zip(series[1:-1], others))

    def replace(edges):
        return edges - {(p, y)} | arcs

    result = Witness(witness.root, witness.taxa | set(others), replace(witness.edges),
                     tuple(map(replace, witness.images)))
    return result.check(limit=witness.rank)


@dataclass(frozen=True)
class Reduced:
    root: str
    taxa: Taxa
    trees: tuple[Tree, ...]
    history: tuple[tuple[str, str], ...]
    anchors: tuple[tuple[str, ...], ...]
    original: Taxa
    expected: tuple

    def restore(self, witness):
        require(witness.root == self.root and witness.taxa == self.taxa, "wrong instance")
        witness.check(expected=tuple(profile(self.root, t, self.taxa) for t in self.trees))
        saved_rank = witness.rank
        current = avoid_names(witness, self.original)
        for anchor in self.anchors:
            current = expand_chain(current, anchor, self.original)
        for a, b in reversed(self.history):
            current = add_cherry(avoid_names(current, self.original), a, b)
        require(current.taxa == self.original, "missing original taxa")
        return current.check(expected=self.expected, limit=saved_rank)


def reduced_instances(root, taxa, trees, k):
    """Enumerate the strict chain choices under the generator bound."""
    require(k >= 0 and len(trees) == 4, "invalid budget or number of trees")
    original = frozenset(taxa)
    expected = tuple(profile(root, t, original, binary=True) for t in trees)
    taxa, trees, history = cherry_reduction(root, original, trees)
    if len(taxa) == 1:
        yield Reduced(root, taxa, trees, history, (), original, expected)
        return
    paths = strict_chains(root, taxa, trees)
    if len(paths) > 10 * k - 2:
        return
    active = [path for path in paths if len(path) > 1]
    for size in range(len(active), -1, -1):
        for anchors in combinations(active, size):
            leaves = taxa - {x for path in anchors for x in path[1:]}
            if len(leaves) <= 10 * k - 2:
                yield Reduced(root, leaves, restricted(root, trees, leaves),
                              history, anchors, original, expected)
