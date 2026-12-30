"""Exact overlap scores on ranked histories, with optional replay of DISCO."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product

DISCO_HASH = "093d306080beff98b176b30b92f8ddf7e7bac976a408e5ca7c5cd221377e13d1"
SPLITS = ("AB", "AC", "AD", "none")


def histories(forest):
    if len(forest) == 1:
        yield forest[0]
        return
    for i, j in combinations(range(len(forest)), 2):
        rest = tuple(t for k, t in enumerate(forest) if k not in (i, j))
        yield from histories(rest + ((forest[i], forest[j]),))


def rootings(tree):
    """Suppress the degree-two vertex and orient the graph at every edge."""
    graph = {}

    def add(x):
        if isinstance(x, str):
            graph[x] = []
            return x
        u = len(graph)
        graph[u] = []
        for child in x:
            v = add(child)
            graph[u].append(v)
            graph[v].append(u)
        return u

    a, b = map(add, tree)
    graph[a].append(b)
    graph[b].append(a)

    def orient(u, parent):
        if isinstance(u, str):
            return u
        return tuple(sorted((orient(v, u) for v in graph[u] if v != parent), key=repr))

    edges = [tuple(sorted((orient(u, v), orient(v, u)), key=repr))
             for u in graph for v in graph[u] if repr(u) < repr(v)]
    return tuple(sorted(edges, key=repr))


@cache
def leaves(tree):
    if isinstance(tree, str):
        return frozenset((tree,))
    return leaves(tree[0]) | leaves(tree[1])


@cache
def support(tree):
    return frozenset(x[0] for x in leaves(tree))


def overlap(tree):
    return bool(support(tree[0]) & support(tree[1]))


@cache
def cost(tree):
    if isinstance(tree, str):
        return 0
    left, right = tree
    a, b = support(left), support(right)
    local = 1 + int(a != a | b) + int(b != a | b) if a & b else 0
    return cost(left) + cost(right) + local


def split(pair):
    return "".join(sorted(pair if "A" in pair else set("ABCD") - pair))


def quartet(tree):
    if len(leaves(tree)) == 2:
        return split(support(tree))
    return quartet(next(t for t in tree if len(leaves(t)) >= 2))


@cache
def prune(tree, current):
    """Enumerate both pruning choices at each tie."""
    if isinstance(tree, str):
        return ((tree, ()),)
    left, right = tree
    options = []
    for (x, xs), (y, ys) in product(prune(left, current), prune(right, current)):
        done = xs + ys
        if not overlap(tree):
            options.append(((x, y), done))
            continue
        sizes = (x, y) if current else (left, right)
        a, b = map(lambda t: len(support(t)), sizes)
        if a <= b:
            options.append((y, done + (x,)))
        if b <= a:
            options.append((x, done + (y,)))
    return tuple(options)


def disco_vote(tree, current):
    votes = set()
    for retained, emitted in prune(tree, current):
        out = (retained,) + emitted
        assert all(len(support(x)) == len(leaves(x)) for x in out)
        full = [x for x in out if len(support(x)) == 4]
        assert len(full) <= 1
        votes.add(quartet(full[0]) if full else "none")
    assert len(votes) == 1
    return votes.pop()


def lca(tree, marked):
    while not isinstance(tree, str):
        left, right = tree
        if marked <= leaves(left):
            tree = left
        elif marked <= leaves(right):
            tree = right
        else:
            return tree
    raise ValueError("The marked set requires distinct leaves")


def pl_vote(tree):
    """Count speciation-driven quartets once per anchor LCA."""
    classes = {}
    cells = [[x for x in leaves(tree) if x[0] == a] for a in "ABCD"]
    for marked in product(*cells):
        if any(overlap(lca(tree, set(triple))) for triple in combinations(marked, 3)):
            continue
        anchors = set()
        pairs = set()
        for i, j in combinations(marked, 2):
            v = lca(tree, {i, j})
            count = len(leaves(v).intersection(marked))
            if count in (2, 3):
                anchors.add(v)
            if count == 2:
                pairs.add(split({i[0], j[0]}))
        assert len(anchors) == 2 and len(pairs) == 1
        key = lca(tree, frozenset().union(*(leaves(v) for v in anchors)))
        assert classes.setdefault(key, next(iter(pairs))) in pairs
    assert len(classes) <= 1
    return next(iter(classes.values()), "none")


def newick(tree):
    if isinstance(tree, str):
        return tree
    return "(" + ",".join(map(newick, tree)) + ")"


def replay(disco, tree, minimum, vote):
    family = disco.treeswift.read_tree_newick(newick(tree) + ";")
    species = lambda label: label[0]
    root, value, _ = disco.get_min_root(family, species)
    assert value == minimum
    disco.reroot_on_edge(family, root)
    disco.tag(family, species)

    def from_node(v):
        if v.is_leaf():
            return v.get_label()
        assert v.num_children() == 2
        return tuple(map(from_node, v.child_nodes()))

    assert cost(from_node(family.root)) == minimum
    full = [from_node(t.root) for t in disco.decompose(family)
            if t.num_nodes(internal=False) >= 4]
    assert ([quartet(t) for t in full] or ["none"]) == [vote]


def count(forest, disco):
    distribution = Counter(rootings(t) for t in histories(forest))
    totals = Counter()
    internals = Counter()
    for edges, weight in distribution.items():
        internal = [t for t in edges if all(isinstance(x, tuple) for x in t)]
        n = len(leaves(edges[0]))
        assert len(set(edges)) == len(edges) == 2*n - 3
        assert len(internal) == n - 3
        for candidates, bins in ((edges, totals), (internal, internals)):
            value = min(map(cost, candidates))
            best = [t for t in candidates if cost(t) == value]
            votes = []
            for t in best:
                vote = pl_vote(t)
                assert vote == disco_vote(t, False) == disco_vote(t, True)
                votes.append(vote)
                bins[vote] += Fraction(weight, len(best))
            if candidates is internal:
                assert len(set(votes)) == 1
                if disco is not None:
                    for t in internal:
                        replay(disco, t, value, votes[0])
                        replay(disco, (t[0], *t[1]), value, votes[0])
    return tuple(internals[k] for k in SPLITS), tuple(totals[k] for k in SPLITS)


def scan_counts(forest, disco):
    """DISCO tests the initial edge first, then the remaining internal edges."""
    sample = Counter(histories(forest))
    random_edge = Counter()
    initial_edge = Counter()
    by_shape = Counter()
    first = {}
    for tree, weight in sample.items():
        edges = rootings(tree)
        by_shape[edges] += weight
        if edges not in first:
            inside = [t for t in edges if all(isinstance(x, tuple) for x in t)]
            first[edges] = min(inside, key=cost)
        winner = tree if cost(tree) <= cost(first[edges]) else first[edges]
        initial_edge[disco_vote(winner, False)] += weight
    for edges, weight in by_shape.items():
        for t in edges:
            winner = t if cost(t) <= cost(first[edges]) else first[edges]
            vote = disco_vote(winner, False)
            assert vote == disco_vote(winner, True) == pl_vote(winner)
            random_edge[vote] += Fraction(weight, len(edges))
            if disco is not None:
                replay(disco, t, cost(winner), vote)
    return tuple(initial_edge[k] for k in SPLITS), tuple(random_edge[k] for k in SPLITS)


def relabellings():
    """Exchange the repeated species, the singleton species and the copies within species."""
    for repeated, single, a, b in product(("AB", "BA"), ("CD", "DC"), ("ab", "ba"), ("ab", "ba")):
        yield {"Aa": repeated[0] + a[0], "Ab": repeated[0] + a[1],
               "Ba": repeated[1] + b[0], "Bb": repeated[1] + b[1],
               "C": single[0], "D": single[1]}


def unrooted_code(edges, mapping):
    """Minimize over rooting edges and child orders while preserving individual copies."""
    def encode(t):
        if isinstance(t, str):
            return mapping[t]
        return "(" + ",".join(sorted(encode(x) for x in t)) + ")"
    return min(map(encode, edges))


def joint_counts(forest):
    """Compare minimum-cost root sets against the initial Kingman histories."""
    oracle = Counter()
    by_shape = Counter()
    for tree in histories(forest):
        split_name = pl_vote(tree)
        assert split_name == disco_vote(tree, False) == disco_vote(tree, True)
        oracle[split_name] += 1
        by_shape[rootings(tree)] += 1
    joint = Counter()
    shapes = set()
    for edges, weight in by_shape.items():
        low = min(map(cost, edges))
        winners = [t for t in edges if cost(t) == low]
        inside = [t for t in edges if all(isinstance(x, tuple) for x in t)]
        all_votes = tuple(sorted(set(map(pl_vote, winners))))
        inside_vote = pl_vote(min(inside, key=cost))
        joint[all_votes, inside_vote] += weight
        if len(all_votes) == 1:
            continue
        internal = sorted(pl_vote(t) for t in winners if t in inside)
        pendant = sorted(pl_vote(t) for t in winners if t not in inside)
        codes = [(mapping, unrooted_code(edges, mapping)) for mapping in relabellings()]
        assert len(codes) == 16
        if "AB" in all_votes:
            assert internal == [inside_vote]
            assert pendant == ["AB", "AB", inside_vote]
            shapes.add(min(code for _, code in codes))
        else:
            assert internal == [] and pendant == ["AC", "AC", "AD", "AD"]
            identity = unrooted_code(edges, {x: x for x in leaves(edges[0])})
            assert any(mapping["C"] == "D" and mapping["Aa"][0] == "A" and code == identity
                       for mapping, code in codes)
    return tuple(oracle[k] for k in SPLITS), joint, shapes


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--disco", help="path to DISCO v1.3.1 source")
    args = parser.parse_args()
    disco = None
    if args.disco:
        with open(args.disco, "rb") as stream:
            assert sha256(stream.read()).hexdigest() == DISCO_HASH
        spec = spec_from_file_location("disco", args.disco)
        disco = module_from_spec(spec)
        spec.loader.exec_module(disco)
    cases = [
        (("A", "B", "C", "D"), (6, 6, 6, 0), (6, 6, 6, 0)),
        (("Aa", "Ab", "B", "C", "D"), (36, 36, 36, 72), (60, 60, 60, 0)),
        ((("Aa", "Ab"), "B", "C", "D"), (6, 6, 6, 0), (6, 6, 6, 0)),
        (("Aa", "Ab", "Ac", "B", "C", "D"), (540, 540, 540, 1080), (828, 828, 828, 216)),
        ((("Aa", "Ab"), "Ac", "B", "C", "D"), (60, 60, 60, 0), (60, 60, 60, 0)),
        (((("Aa", "Ab"), "Ac"), "B", "C", "D"), (6, 6, 6, 0), (6, 6, 6, 0)),
        (("Aa", "Ab", "Ba", "Bb", "C", "D"), (492, 840, 840, 528), (588, 864, 864, 384)),
        (("Aa", "Ab", ("Ba", "Bb"), "C", "D"), (36, 60, 60, 24), (60, 60, 60, 0)),
        ((("Aa", "Ab"), ("Ba", "Bb"), "C", "D"), (6, 6, 6, 0), (6, 6, 6, 0)),
    ]
    for forest, inside, all_edges in cases:
        observed = count(forest, disco)
        assert observed == (inside, all_edges), observed
        print(forest, inside, all_edges)
    historical = [(452, 420, 420, 1408), (38, 38, 38, 66), (6, 6, 6, 0)]
    keys = [((name,), name) for name in SPLITS] + [
        (("AB", "AC"), "AC"), (("AB", "AD"), "AD"), (("AC", "AD"), "none")]
    masses = [(492, 744, 744, 384, 96, 96, 144),
              (36, 36, 36, 0, 24, 24, 24), (6, 6, 6, 0, 0, 0, 0)]
    shapes = set()
    for (forest, _, _), truth, weights in zip(cases[-3:], historical, masses):
        oracle, joint, trees = joint_counts(forest)
        assert oracle == truth
        assert joint == Counter(dict(zip(keys, weights)))
        shapes.update(trees)
        print("Historical root", forest, oracle, "joint bins", weights)
    assert len(shapes) == 1
    print("Mixed AB ties:", next(iter(shapes)))
    for theta in (Fraction(0), Fraction(1, 2), Fraction(1)):
        gaps = []
        for ab, ac, ad, absent, u, v, w in masses[:2]:
            first = ab + (u + v) * theta
            second = ac + u * (1 - theta) + Fraction(w, 2)
            gaps.append((second - first) / (ab + ac + ad + absent + u + v + w))
        assert gaps[0] - 2 * gaps[1] == (156 * theta - 55) / 225
    assert all(Fraction(k, 9 * 2**5) != Fraction(55, 156) for k in range(9 * 2**5 + 1))
    scans = [
        ((508, 848, 848, 496), (Fraction(1604, 3), Fraction(2552, 3), Fraction(2552, 3), 464)),
        ((44, 60, 60, 16), (Fraction(140, 3), 60, 60, Fraction(40, 3))),
        ((6, 6, 6, 0), (6, 6, 6, 0)),
    ]
    for (forest, _, _), expected in zip(cases[-3:], scans):
        observed = scan_counts(forest, disco)
        assert observed == expected, observed
        print("DISCO input edges", forest, *observed)
    for j, value in enumerate([Fraction(7, 135), Fraction(7, 225)]):
        d0, d1 = [Fraction(row[j][1] - row[j][0], sum(row[j])) for row in scans[:2]]
        assert 2*d1 - d0 == value
    internal_gap = Fraction(2*(60-36), 180) - Fraction(840-492, 2700)
    complete_gap = Fraction(864-588, 2700)
    assert internal_gap == Fraction(31, 225) and complete_gap == Fraction(23, 225)


if __name__ == "__main__":
    main()
