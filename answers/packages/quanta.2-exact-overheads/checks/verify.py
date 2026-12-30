"""Independent quartet enumeration, native averaging witnesses and QUBO batch checks."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from direct_qubo import Tree, build, locus
from reuse import Job, decode, encode_chains, energy, next_fit, pack


def tree(nested):
    children, labels = [], {}
    def add(item):
        i = len(children)
        children.append(())
        if isinstance(item, int):
            labels[i] = item
        else:
            children[i] = tuple(add(child) for child in item)
        return i
    add(nested)
    return Tree(tuple(children), labels)


def random_tree(labels, rng):
    clusters = list(labels)
    while len(clusters) >= 2:
        positions = sorted(rng.sample(range(len(clusters)), rng.randint(2, min(4, len(clusters)))))
        groups = tuple(clusters[i] for i in positions)
        clusters = [item for i, item in enumerate(clusters) if i not in positions] + [groups]
    return tree(clusters[0])


def distances(network):
    adj = [[] for _ in network.children]
    for u, children in enumerate(network.children):
        for v in children:
            adj[u].append(v)
            adj[v].append(u)
    out = {}
    for vertex in network.taxa:
        stack = [(vertex, -1, 0)]
        while stack:
            v, parent, dist = stack.pop()
            if v in network.taxa:
                out[network.taxa[vertex], network.taxa[v]] = dist
            stack.extend((u, v, dist + 1) for u in adj[v] if u != parent)
    return out


def key(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def categorize(network):
    dist = distances(network)
    for a, b, c, d in combinations(sorted(network.taxa.values()), 4):
        candidates = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
        scores = [dist[u, v] + dist[x, y] for (u, v), (x, y) in candidates]
        minimum = min(scores)
        split = candidates[scores.index(minimum)] if scores.count(minimum) == 1 else None
        yield (a, b, c, d), split


def map_records(forest):
    records = defaultdict(Fraction)
    for network, weight in forest:
        for labels, split in categorize(network):
            if split is not None:
                ((a, b), (c, d)) = split
                records[key(a, b, c, d)] += weight
    return records


def map_units(records, block, fresh, mean=False):
    mapped = defaultdict(Fraction)
    count = Counter()
    for ((a, b), (c, d)), weight in records.items():
        if not weight:
            continue
        units = [fresh if x in block else x for x in (a, b, c, d)]
        if len(set(units)) < 4:
            continue
        new = key(*units)
        mapped[new] += weight
        count[new] += 1
    return {q: w / count[q] if mean else w for q, w in mapped.items()}


def matrix_records(records, A, B):
    coeff = defaultdict(Fraction)
    for ((a, b), (c, d)), w in records.items():
        for v in (a, b, c, d):
            coeff[v, v] += (A - 2*B) * w
        for edge in ((a, b), (c, d)):
            coeff[tuple(sorted(edge))] -= 2*A*w
        for u, v in product((a, b), (c, d)):
            coeff[tuple(sorted((u, v)))] += 2*B*w
    return {q: w for q, w in coeff.items() if w}


def oracle(network, units, weights):
    sibling, unresolved, total = Counter(), Counter(), Counter()
    records = defaultdict(Fraction)
    for quartet, split in categorize(network):
        labels = [units[t] for t in quartet]
        if len(set(labels)) < 4:
            continue
        weight = Fraction(1)
        for x in quartet:
            weight *= weights[x]
        for edge in combinations(sorted(labels), 2):
            total[edge] += weight
            if split is None:
                unresolved[edge] += weight
        if split is not None:
            ((a, b), (c, d)) = split
            sibling[tuple(sorted((units[a], units[b])))] += weight
            sibling[tuple(sorted((units[c], units[d])))] += weight
            records[key(units[a], units[b], units[c], units[d])] += weight
    return sibling, unresolved, total, records


def coeff_check(rng, stats):
    A, B = Fraction(9, 7), Fraction(2, 5)
    for n in range(4, 13):
        for _ in range(24):
            labels = rng.sample(range(n + 3), n)
            network = random_tree(labels, rng)
            units = {i: rng.randrange(max(4, (n + 1) // 2)) for i in range(n + 3)}
            if _ % 3 == 0:
                units = {i: i for i in range(n + 3)}
            weights = {i: Fraction(rng.randint(0, 4), rng.randint(1, 4)) for i in range(n + 3)}
            wanted = oracle(network, units, weights)
            actual = locus(network, units, weights)
            for have, expected in zip(actual, wanted[:3]):
                assert Counter(have) == expected
            stats["locus_role_matrices"] += 3
            expected_matrix = matrix_records(wanted[3], A, B)
            actual_matrix = build([(network, 1)], units, weights, A, B)
            assert actual_matrix == expected_matrix
            stats["exact_qubo_matrices"] += 1
            larger = random_tree(rng.sample(range(n + 3), rng.randint(2, n + 3)), rng)
            combined = build([(network, 1), (larger, Fraction(2, 3))], units, weights, A, B)
            reference = dict(wanted[3])
            for q, w in oracle(larger, units, weights)[3].items():
                reference[q] = reference.get(q, 0) + Fraction(2, 3) * w
            assert combined == matrix_records(reference, A, B)
            stats["exact_qubo_matrices"] += 1

    # The actual mean over existing quartet records is nonlinear in the input loci.
    g1 = tree(((0, 1), (2, (3, 4))))
    g2 = tree((0, (1, 4), (2, 3)))
    marked = key(0, 1, 2, 5)
    separate = [map_units(map_records([(g, 1)]), {3, 4}, 5, mean=True) for g in (g1, g2)]
    joint = map_units(map_records([(g1, 1), (g2, 1)]), {3, 4}, 5, mean=True)
    assert separate[0][marked] == separate[1][marked] == 1
    assert joint[marked] == Fraction(3, 2)
    qe = (0, 1)
    assert matrix_records(joint, A, B)[qe] != sum(matrix_records(s, A, B)[qe] for s in separate)
    stats["native_mean_obstruction"] = 1

    # Ensure full three-topology support using synthetic loci specifically for any missing records.
    label_set = set(range(7))
    forest = [(random_tree(sorted(label_set), rng), 1) for _ in range(50)]
    have = map_records(forest)
    for a, b, c, d in combinations(sorted(label_set), 4):
        for q in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
            if key(*q) not in have:
                x, y, u, v = q
                forest.append((tree(((x, y), (u, v), *sorted(label_set - {a, b, c, d}))), 1))
    support = map_records(forest)
    assert len(support) == 3 * len(tuple(combinations(range(7), 4)))
    for mean, source in ((True, forest), (False, forest[:8])):
        current = map_records(source)
        units = dict(enumerate(range(7)))
        weights = dict.fromkeys(range(7), Fraction(1))
        for block, fresh in (({5, 6}, 7), ({1, 7}, 8), ({0, 8}, 9)):
            current = map_units(current, block, fresh, mean=mean)
            for i, unit in units.items():
                if unit in block:
                    units[i] = fresh
                    if mean:
                        weights[i] /= len(block)
            assert build(source, units, weights, A, B) == matrix_records(current, A, B)
            stats["recursive_coefficient_matches"] += 1


def packing_check(rng, stats):
    for capacity in range(4, 21):
        for _ in range(30):
            jobs = [
                (j, Job(tuple(range(size)), {}))
                for j, size in enumerate(rng.randint(1, 2 * capacity) for _ in range(25))
            ]
            batches, oversize = next_fit(jobs, capacity)
            total = sum(len(job.variables) for _, job in jobs)
            total -= sum(len(job.variables) for _, job in oversize)
            loads = [sum(len(job.variables) for _, job in b) for b in batches]
            assert sum(loads) == total and max(loads, default=0) <= capacity
            assert len(loads) <= -(-2 * total // capacity)
            assert all(a + b > capacity for a, b in zip(loads, loads[1:]))
            assert sorted(name for batch in batches for name, _ in batch) == [
                name for name, job in jobs if len(job.variables) <= capacity
            ]
            stats["frontier_packing_checks"] += 1

    batch = [
        ("left", Job(tuple("abcd"), {("a", "a"): 1, ("a", "b"): -3, ("c", "d"): 2})),
        ("right", Job(tuple("abcd"), {("a", "d"): -4, ("b", "b"): 2, ("b", "c"): -1})),
    ]
    scaled, slots = pack(batch, scales={"left": Fraction(2, 3), "right": Fraction(3, 7)})
    samples = list(product((0, 1), repeat=8))
    for sample in samples:
        a, b = ({v: sample[i] for v, i in slots[name].items()} for name, _ in batch)
        expected = Fraction(2, 3) * energy(batch[0][1].qubo, a) + Fraction(3, 7) * energy(batch[1][1].qubo, b)
        assert energy(scaled, sample) == expected
        stats["exact_packed_energies"] += 1
    for name, job in batch:
        candidate, cost = decode(job, slots[name], samples)
        candidates = [dict(zip(job.variables, bits)) for bits in product((0, 1), repeat=4) if sum(bits) == 2]
        assert candidate in candidates and cost == min(energy(job.qubo, a) for a in candidates)
        stats["decoded_valid_job_optima"] += 1

    # A logical 4-clique embedded by four disjoint chains and selected inter-chain couplers.
    logical = {(0, 0): 2, (1, 1): -7, (0, 1): -3, (0, 2): 1, (2, 3): -5, (3, 3): 4}
    chains = {j: (2*j, ((2*j, 2*j+1),)) for j in range(4)}
    links = {(u, v): (2*u + 1, 2*v) for u, v in combinations(range(4), 2)}
    physical = encode_chains(logical, chains, links, 23)
    smallest = min(energy(physical, sample) for sample in samples)
    assert smallest == min(energy(logical, bits) for bits in product((0, 1), repeat=4))
    for sample in samples:
        if energy(physical, sample) == smallest:
            assert all(sample[2*j] == sample[2*j+1] for j in range(4))
        stats["physical_assignments_checked"] += 1


if __name__ == "__main__":
    rng = random.Random(20261204)
    stats = Counter()
    coeff_check(rng, stats)
    packing_check(rng, stats)
    print(json.dumps(stats, indent=2, sort_keys=True))
