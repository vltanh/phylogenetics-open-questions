"""Independent exact quartet oracle and optional execution with native IQ-NET weights."""

from argparse import ArgumentParser
from collections import deque
from itertools import permutations
from pathlib import Path
from random import Random
from hashlib import sha256
import re
import json
from math import exp

from sparse_puzzling import NativeVotes, grow_tree, newick, predictions_for, splits

PINS = json.loads(Path(__file__).with_name('native-pins.json').read_text())


def check_native_source(native):
    expected = {**PINS['source_files_sha256'], PINS['checkpoint']: PINS['checkpoint_sha256']}
    for relative, digest in expected.items():
        if sha256((native / relative).read_bytes()).hexdigest() != digest:
            raise ValueError(f'native IQ-NET file does not match the pin: {relative}')


def extend(graph, edge, taxon, internal):
    a, b = edge
    result = {v: set(neighbors) for v, neighbors in graph.items()}
    result[a].remove(b)
    result[b].remove(a)
    result[a].add(internal)
    result[b].add(internal)
    result[internal] = {a, b, taxon}
    result[taxon] = {internal}
    return result


def all_graphs(n):
    graphs = [{0: {n}, 1: {n}, 2: {n}, n: {0, 1, 2}}]
    for k in range(3, n):
        graphs = [extend(g, (a, b), k, n + k - 2)
                  for g in graphs for a, ns in g.items() for b in ns if a < b]
    return graphs


def random_graph(n, rng, caterpillar=False):
    g = {0: {n}, 1: {n}, 2: {n}, n: {0, 1, 2}}
    for k in range(3, n):
        edge = (k - 1, next(iter(g[k - 1]))) if caterpillar else rng.choice(
            [(a, b) for a, ns in g.items() for b in sorted(ns) if a < b])
        g = extend(g, edge, k, n + k - 2)
    return g


def metric(graph, terminal_nodes):
    out = {}
    for root in terminal_nodes:
        dist = {root: 0}
        todo = deque([root])
        while todo:
            v = todo.popleft()
            for u in graph[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    todo.append(u)
        out[root] = dist
    return out


def exact_votes(graph, names):
    distance = metric(graph, names)
    reverse = {label: v for v, label in names.items()}

    def vote(quartet):
        a, b, c, d = [reverse[x] for x in quartet]
        sums = (distance[a][b] + distance[c][d], distance[a][c] + distance[b][d],
                distance[a][d] + distance[b][c])
        assert sums.count(min(sums)) == 1
        return tuple(int(x == min(sums)) for x in sums)

    return vote


def validate_trace(trace, order):
    by_taxon = {taxon: 0 for taxon in order[3:]}
    for step in trace:
        by_taxon[step['quartet'][0]] += 1
        assert sum(step['arm_sizes']) == step['candidate_count']
        assert max(step['arm_sizes']) <= (step['candidate_count'] + 1) // 2
    for k, taxon in enumerate(order[3:], 3):
        assert by_taxon[taxon] <= (2 * k - 4).bit_length()


def noiseless():
    rng = Random(20261203)
    count = 0
    for n in range(3, 7):
        names = {i: f'taxon-{i}' for i in range(n)}
        for graph in all_graphs(n):
            vote = exact_votes(graph, names)
            for k in range(3):
                order = list(names.values())
                if k:
                    rng.shuffle(order)
                estimate, labels, trace = grow_tree(order, vote)
                assert splits(estimate, labels) == splits(graph, names)
                validate_trace(trace, order)
                count += 1
    larger = []
    for n in (16, 64, 256, 512):
        for caterpillar in (False, True):
            true = random_graph(n, rng, caterpillar)
            truth = {i: f'taxon-{i:04}' for i in range(n)}
            order = list(truth.values())
            rng.shuffle(order)
            vote = exact_votes(true, truth)
            output, labels, trace = grow_tree(order, vote)
            assert splits(output, labels) == splits(true, truth)
            assert newick(output, labels).endswith(';')
            validate_trace(trace, order)
            larger.append({'taxa': n, 'caterpillar': caterpillar, 'queries': len(trace)})
    scores = (2, 3, 4)
    c = 'abcd'
    pairings = [frozenset((frozenset(pair), frozenset(set(c) - set(pair))))
                for pair in ('ab', 'ac', 'ad')]
    for q in permutations(c):
        reordered = [scores[pairings.index(frozenset((frozenset((q[0], x)),
                    frozenset(set(q) - {q[0], x}))))] for x in q[1:]]
        assert tuple(reordered) == predictions_for(q, lambda _: scores)
    try:
        predictions_for(('a', 'b', 'c', 'd', 'a'), lambda _: scores)
    except ValueError:
        pass
    else:
        raise AssertionError('expected a quartet to contain exactly four entries')
    return {'small_tree_and_order_comparisons': count, 'larger_exact_oracles': larger,
            'quartet_label_permutations': 24}


def simulate_locus(graph, names, columns, rng):
    root = min(v for v in graph if v not in names)
    order = [(root, None)]
    for v, parent in order:
        order.extend((u, v) for u in sorted(graph[v]) if u != parent)
    result = {name: [] for name in names.values()}
    nuc = 'ACGT'
    for _ in range(columns):
        values = {root: rng.randrange(4)}
        for v, parent in order[1:]:
            length = 0.07 if v in names else 0.035
            mut = rng.random() < (3 / 4) * (1 - exp(-4 * length / 3))
            values[v] = (values[parent] + (rng.randrange(1, 4) if mut else 0)) % 4
        for v, name in names.items():
            result[name].append(nuc[values[v]])
    return {name: ''.join(series) for name, series in result.items()}


def run_native(native):
    check_native_source(native)
    rng = Random(20261204)
    report = []
    match_count = 0
    for n in (8, 16, 32):
        graph = random_graph(n, rng)
        names = {i: f'taxon-{i:03}' for i in range(n)}
        loci = [simulate_locus(graph, names, 4000, rng) for _ in range(5)]
        voter = NativeVotes(native, loci)
        from infer_tree import encode_msa
        subset = sorted(names.values())[:4]
        for q in permutations(subset):
            rows = {name: voter.loci[0][name] for name in q}
            codes = (voter.np.stack(list(rows.values())) * voter.n_sites).sum(axis=0)
            adapted = voter.np.bincount(codes, minlength=625) / codes.size
            assert voter.np.array_equal(adapted, encode_msa(rows))
            match_count += 1
        order = sorted(voter.taxa)
        estimate, labels, trace = grow_tree(order, voter)
        expected = splits(graph, names)
        retrieved = splits(estimate, labels)
        validate_trace(trace, order)
        report.append({'taxa': n, 'queries': len(trace), 'model_predictions': voter.locus_predictions,
                       'correct_splits': len(expected & retrieved), 'possible_splits': len(expected)})
    return report, match_count


def turtle_regions(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == PINS['turtle_sha256']
    text = raw.decode('ascii')
    rows = {}
    matrix = re.split(r'(?i)\bmatrix\b', text, maxsplit=1)[1].split(';', 1)[0]
    for line in matrix.splitlines():
        line = line.strip()
        if line and not line.startswith('['):
            name, sites = line.split()
            rows.setdefault(name, []).append(sites.upper())
    rows = {name: ''.join(pieces) for name, pieces in rows.items()}
    boundaries = [tuple(map(int, row)) for row in re.findall(
        r'(?i)\bcharset\s+\S+\s*=\s*(\d+)\s*-\s*(\d+)\s*;', text)]
    assert len(rows) == 16 and set(map(len, rows.values())) == {187026}
    assert len(boundaries) == 248 and sum(b - a + 1 for a, b in boundaries) == 187026
    return [{name: sites[a - 1:b] for name, sites in rows.items()} for a, b in boundaries]


def run_turtle(native, dataset):
    loci = turtle_regions(dataset)
    turtles = {'caretta', 'chelonoidis_nigra', 'emys_orbicularis', 'phrynops'}
    archosaurs = {'Gallus', 'Taeniopygia', 'alligator', 'caiman'}
    records = []
    for trim in (False, True):
        sample = ([{key: ''.join(base for i, base in enumerate(sites) if i % 3 != 2)
                    for key, sites in locus.items()} for locus in loci] if trim else loci)
        voter = NativeVotes(native, sample)
        for seed in (None, 1, 2, 3, 4):
            order = sorted(voter.taxa)
            if seed is not None:
                Random(seed).shuffle(order)
            g, labels, trace = grow_tree(order, voter)
            leaves = set(labels.values())
            side_set = {side for partition in splits(g, labels) for side in partition}
            queried = {tuple(sorted(step['quartet'])) for step in trace}
            validate_trace(trace, order)
            records.append({'omit_third_positions': trim, 'seed': seed, 'queries': len(queried),
                            'locus_predictions': sum(sum(voter.cached[q]) for q in queried),
                            'unobserved_queries': sum(not sum(voter.cached[q]) for q in queried),
                            'turtle_split': turtles in side_set,
                            'archosaur_split': archosaurs in side_set,
                            'turtle_plus_archosaur_split': turtles | archosaurs in side_set,
                            'topology': newick(g, labels), 'taxa': len(leaves)})
    return records


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--native', type=Path)
    parser.add_argument('--turtle', type=Path, help='pinned Chiari nucleotide Nexus benchmark')
    args = parser.parse_args()
    result = noiseless()
    if args.native:
        result['native_synthetic_jc'], result['native_encoder_equalities'] = run_native(args.native)
        if args.turtle:
            result['native_turtle'] = run_turtle(args.native, args.turtle)
    print(json.dumps(result, indent=2, sort_keys=True))
