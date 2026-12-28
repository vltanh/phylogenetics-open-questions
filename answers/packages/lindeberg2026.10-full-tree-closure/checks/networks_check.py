"""Compare the reductions, graph semantics, literal saturation and finite intersections."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from cubic import Circuit, approximate, approximate_cubic, covers, decode, encode, split
from relations import faithful, labels, plus, profile, relation, represents, witness
from verify import literal_plus, reachable


def subsets(items, bound=None):
    entries = sorted(items)
    for k in range((len(entries) if bound is None else bound) + 1):
        yield from map(set, combinations(entries, k))


def graph_order(root, leaf, arcs, shallow=False):
    """Find minimal common ancestors by reverse traversal of the actual graph."""
    incoming = {v: set() for v in arcs}
    for v, row in arcs.items():
        assert len(row) != 1
        for u in row:
            incoming[u].add(v)
    assert [v for v in arcs if not incoming[v]] == [root]
    assert set(leaf.values()) == {v for v, row in arcs.items() if not row}

    @lru_cache(maxsize=None)
    def ancestors(v):
        return {v}.union(*(ancestors(u) for u in incoming[v]))

    @lru_cache(maxsize=None)
    def depth(v):
        return max((1 + depth(u) for u in incoming[v]), default=0)

    for v in arcs:
        assert root in ancestors(v)
        if shallow:
            assert depth(v) <= 2
    least = {}
    for pair in labels(leaf):
        common = set.intersection(*(ancestors(leaf[x]) for x in pair))
        minima = [v for v in common if arcs[v].isdisjoint(common)]
        assert minima
        if len(minima) == 1:
            least[pair] = minima[0]
    return {(p, q) for p, a in least.items() for q, b in least.items() if b in ancestors(a)}


def all_orders(n, counts):
    leaves = range(n)
    pairs = list(combinations(leaves, 2))
    options = [[None] + [set(p) | s for s in subsets(set(leaves) - set(p))] for p in pairs]
    for choices in product(*options):
        masks = {(x,): {x} for x in leaves}
        masks.update((p, c) for p, c in zip(pairs, choices, strict=True) if c is not None)
        order = relation(masks)
        if any(not masks[p] <= masks[q] for p, q in order):
            try:
                profile(leaves, order)
            except ValueError:
                counts["rejected_incoherent_profiles"] += 1
                continue
            raise AssertionError("incoherent profile accepted")
        assert profile(leaves, order) == masks
        assert graph_order(*witness(leaves, order)) == order
        counts["full_orders_by_graph"] += 1
        yield order


def intersect_orders(n, orders, counts):
    """Intersect the actual full orders realizing each tested raw relation."""
    leaves = range(n)
    singletons = {(x,) for x in leaves}
    domain = sorted(labels(leaves))
    for arcs in subsets(product(domain, repeat=2), 3 if n == 3 else None):
        raw = reachable(arcs, singletons)
        consistent = []
        for order in orders:
            realizes = arcs <= order and all(
                ((q, p) in order) == (q in raw[p]) for p, q in arcs)
            assert realizes == faithful(order, arcs)
            if realizes:
                consistent.append(order)
        closure = literal_plus(arcs, singletons)
        assert plus(leaves, arcs) == closure
        if consistent:
            assert set.intersection(*consistent) == closure
            assert represents(leaves, closure, arcs)
            counts["realizable_intersections"] += 1
        else:
            assert not represents(leaves, closure, arcs)
            counts["unrealizable_relations"] += 1


def orientation():
    leaves = range(3)
    masks = {(x,): {x} for x in leaves}
    masks.update({p: set(leaves) for p in combinations(leaves, 2)})
    full = relation(masks)
    arcs = {((x,), tuple(y for y in leaves if y != x)) for x in leaves}
    assert represents(leaves, full, arcs)
    arcs.add(((0, 1), (0, 2)))
    assert plus(leaves, arcs) == full
    assert not represents(leaves, full, arcs)


def trap_test(circuit, seed):
    """Direct universal test of the nonempty-set condition in Circuit.Hits."""
    for trap in subsets(set(circuit.nodes) - seed):
        if trap and all(not trap.isdisjoint(circuit.parents[v]) for v in trap):
            return False
    return True


def circuit_checks(circuit, counts, exhaustive=True):
    order = circuit.order()
    diagonals = {(x,) for x in circuit.leaves}
    result = approximate(circuit.leaves, order)
    assert represents(circuit.leaves, order, result)
    assert 3 * len(result) <= 8 * len(circuit.parents)
    names = list(circuit.leaves)
    random.Random(109).shuffle(names)
    renamed = {(tuple(sorted(names[i] for i in p)), tuple(sorted(names[j] for j in q)))
               for p, q in order}
    renamed_result = approximate(names, renamed)
    assert represents(names, renamed, renamed_result)
    assert literal_plus(renamed_result, diagonals) == renamed
    assert 3 * len(renamed_result) <= 8 * len(circuit.parents)
    assert graph_order(*witness(circuit.leaves, order), shallow=True) == order
    proper = [p for p, q in order if p == q and len(p) == 2]
    assert all(set(p).isdisjoint(q) for p, q in combinations(proper, 2))
    assert all(p == q or (q, p) not in order for p, q in order)
    must = circuit.mandatory()
    assert len(must) == 2 * len(circuit.nodes)
    if exhaustive:
        for arc in must:
            assert literal_plus(order - {arc}, diagonals) != order
        for seeds in subsets(circuit.nodes):
            hit = trap_test(circuit, seeds)
            assert circuit.hits(seeds) == hit
            arcs = circuit.arcs(seeds)
            assert len(arcs) == len(must) + len(seeds)
            assert represents(circuit.leaves, order, arcs) == hit
            assert (literal_plus(arcs, diagonals) == order) == hit
            counts["circuit_seed_tests"] += 1
    counts["shallow_network_witnesses"] += 1


def circuit_family(counts):
    for n in (3, 4):
        nodes = set(range(n))
        choices = [list(combinations(sorted(nodes - {v}), 2)) for v in range(n)]
        for parents in product(*choices):
            if set().union(*parents) == nodes:
                circuit_checks(Circuit(parents), counts)

    circuit = Circuit(((1, 2), (0, 2), (0, 1)))
    order, must = circuit.order(), circuit.mandatory()
    singletons = {(x,) for x in circuit.leaves}
    for extra in subsets(order - must, 2):
        arcs = must | extra
        if literal_plus(arcs, singletons) == order:
            selected = circuit.extract(arcs)
            assert trap_test(circuit, selected)
            assert 2 == len(selected) == len(extra)
            counts["optimal_small_circuit_generators"] += 1


def graphs():
    yield [[j for j in range(4) if j != i] for i in range(4)]
    yield [[j for j in range(6) if i // 3 != j // 3] for i in range(6)]
    for n in (3, 4, 5):
        yield [[n * i + (v - 1) % n, n * i + (v + 1) % n, n * (1 - i) + v]
               for i in range(2) for v in range(n)]
    yield [[5 * i + (v - d) % 5, 5 * i + (v + d) % 5, 5 * (1 - i) + v]
           for i, d in enumerate((1, 2)) for v in range(5)]


def cubic_checks(counts):
    rng = random.Random(1951)
    for adjacency in graphs():
        for shuffle in (False, True):
            if shuffle:
                for row in adjacency:
                    rng.shuffle(row)
            circuit = split(adjacency)
            circuit_checks(circuit, counts, exhaustive=False)
            order = circuit.order()
            singles = {(x,) for x in circuit.leaves}
            n = len(adjacency)
            tau = n
            for cover in subsets(range(n)):
                valid = covers(adjacency, cover)
                assert valid == circuit.hits({2 * v for v in cover})
                if valid:
                    tau = min(tau, len(cover))
                    arcs = encode(adjacency, cover)
                    assert decode(adjacency, arcs) == cover
                    assert len(arcs) == 4 * n + len(cover)
                    if len(cover) == tau:
                        assert literal_plus(arcs, singles) == order
                    counts["cover_roundtrips"] += 1
            optimum = 4 * n + tau
            assert optimum <= 9 * tau
            greedy = approximate_cubic(adjacency)
            assert represents(circuit.leaves, order, greedy)
            assert 18 * len(greedy) <= 19 * optimum
            assert len(decode(adjacency, greedy)) * 4 <= 3 * n
            if n <= 6:
                assert min(len(s) for s in subsets(circuit.nodes) if circuit.hits(s)) == tau
            for _ in range(40):
                seeds = {v for v in circuit.nodes if rng.randrange(2)}
                arcs = circuit.arcs(seeds)
                if rng.randrange(2):
                    arcs |= {a for a in order if rng.randrange(5) == 0}
                if literal_plus(arcs, singles) == order:
                    cover = decode(adjacency, arcs)
                    assert covers(adjacency, cover)
                    assert len(cover) - tau <= len(arcs) - optimum
                    counts["projected_generators"] += 1


if __name__ == "__main__":
    counts = Counter()
    for n in range(1, 5):
        orders = list(all_orders(n, counts))
        if n < 4:
            intersect_orders(n, orders, counts)
    orientation()
    circuit_family(counts)
    cubic_checks(counts)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
