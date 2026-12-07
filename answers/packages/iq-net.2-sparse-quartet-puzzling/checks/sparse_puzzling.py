"""Query a quartet scorer only on the insertion paths of a balanced search."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
import json
import sys


def predictions_for(q, vote):
    """Express canonical scores as the three ways to pair the first input."""
    if len(q) != 4 or len(set(q)) != 4:
        raise ValueError('quartet must contain four different taxa')
    names = tuple(sorted(q))
    scores = vote(names)
    indices = {name: i for i, name in enumerate(names)}
    return tuple(scores[(indices[q[0]] ^ indices[other]) - 1] for other in q[1:])


def neighbors_from(edges):
    graph = {}
    for a, b in edges:
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)
    return graph


def representatives(graph, leaf_names):
    """Return the nearest leaf on every directed edge's far side, with stable ties."""
    root = min(graph)
    nodes = [(root, None)]
    for v, parent in nodes:
        nodes.extend((u, v) for u in sorted(graph[v]) if u != parent)
    answer = {}
    for v, parent in reversed(nodes):
        if parent is not None:
            choices = [answer[v, u] for u in graph[v] if u != parent]
            distance, name = min(choices) if choices else (0, leaf_names[v])
            answer[parent, v] = distance + 1, name
    for v, parent in nodes:
        for u in graph[v]:
            if u == parent:
                continue
            choices = [answer[v, w] for w in graph[v] if w != u]
            distance, name = min(choices) if choices else (0, leaf_names[v])
            answer[u, v] = distance + 1, name
    return {arc: item[1] for arc, item in answer.items()}


def pivot(candidate, full_graph):
    """Minimize the largest remaining arm over full-tree internal vertices."""
    graph = neighbors_from(candidate)
    root = min(graph)
    nodes = [(root, None)]
    for v, mother in nodes:
        nodes.extend((u, v) for u in sorted(graph[v]) if u != mother)
    down = {}
    counts = {}
    for v, mother in reversed(nodes):
        weight = sum(down[u] + 1 for u in graph[v] if u != mother)
        down[v] = weight
        if mother is not None:
            counts[mother, v] = weight + 1
            counts[v, mother] = len(candidate) - weight
    center = min((v for v in graph if len(full_graph[v]) == 3),
                 key=lambda v: (max(counts.get((v, u), 0) for u in full_graph[v]), v))
    arms = sorted(full_graph[center])
    return graph, center, arms, tuple(counts.get((center, u), 0) for u in arms)


def arm_edges(graph, center, neighbor):
    result = []
    todo = [(center, neighbor)]
    for a, b in todo:
        result.append(tuple(sorted((a, b))))
        todo.extend((b, c) for c in sorted(graph[b]) if c != a)
    return result


def grow_tree(order, vote):
    """Assemble an unrooted tree using at most ceil(log2(2*k-3)) votes per insert."""
    if len(order) < 3 or len(set(order)) != len(order):
        raise ValueError('need at least three different taxa')
    count = len(order)
    names = dict(enumerate(order))
    graph = {node: {count} for node in range(3)}
    graph[count] = {0, 1, 2}
    trace = []
    for taxon in range(3, count):
        reps = representatives(graph, names)
        remaining = [(v, u) for v, children in graph.items() for u in children if v < u]
        while len(remaining) > 1:
            local, center, arms, sizes = pivot(remaining, graph)
            q = (names[taxon], *(reps[center, u] for u in arms))
            scores = predictions_for(q, vote)
            feasible = [i for i in range(3) if sizes[i]]
            choice = max(feasible, key=lambda i: (scores[i], -i))
            trace.append({'quartet': q, 'scores': scores, 'choice': choice,
                          'candidate_count': len(remaining), 'arm_sizes': sizes})
            remaining = arm_edges(local, center, arms[choice])
        a, b = remaining[0]
        new_internal = count + taxon - 2
        graph[a].remove(b)
        graph[a].add(new_internal)
        graph[b].remove(a)
        graph[b].add(new_internal)
        graph[new_internal] = {a, b, taxon}
        graph[taxon] = {new_internal}
    return graph, names, trace


def newick(graph, names):
    root = min(v for v in graph if v not in names)
    output = []
    pending = [('open', root, None)]
    while pending:
        action, v, parent = pending.pop()
        if action == 'close':
            output.append(')')
        elif action == 'comma':
            output.append(',')
        elif v in names:
            output.append("'" + names[v].replace("'", "''") + "'")
        else:
            output.append('(')
            children = [u for u in sorted(graph[v]) if u != parent]
            pending.append(('close', v, parent))
            for i in reversed(range(len(children))):
                pending.append(('open', children[i], v))
                if i:
                    pending.append(('comma', v, parent))
    return ''.join(output) + ';'


def splits(graph, names):
    leaves = frozenset(names.values())
    result = set()
    for a, neighbors in graph.items():
        for b in neighbors:
            if a >= b:
                continue
            pending = [(a, b)]
            visited = set()
            for parent, v in pending:
                if v in names:
                    visited.add(names[v])
                pending.extend((v, u) for u in graph[v] if u != parent)
            if 1 < len(visited) < len(leaves) - 1:
                result.add(frozenset((frozenset(visited), leaves - visited)))
    return result


def read_fasta(path):
    sequences = {}
    last = None
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith('>'):
            last = line[1:].strip()
            if not last or last in sequences:
                raise ValueError(f'invalid or duplicate taxon in {path}')
            sequences[last] = []
        else:
            if last is None:
                raise ValueError(f'expected FASTA name before sequence in {path}')
            sequences[last].append(line.upper())
    rows = {key: ''.join(parts) for key, parts in sequences.items()}
    lengths = {len(seq) for seq in rows.values()}
    if len(lengths) != 1 or 0 in lengths:
        raise ValueError(f'expected one positive aligned length in {path}')
    return rows


class NativeVotes:
    """One trained IQ-NET classifier, tallying calls across jointly present loci."""

    def __init__(self, native, loci, threads=1):
        import numpy
        import torch

        sys.path.insert(0, str(Path(native).resolve()))
        from iq_net import IQ_Net_top

        torch.set_num_threads(threads)
        self.model = torch.nn.DataParallel(IQ_Net_top()).eval()
        checkpoint = torch.load(Path(native) / 'model' / 'iq_net_top.pth',
                                map_location='cpu', weights_only=True)
        self.model.load_state_dict(checkpoint['model_state_dict'])
        self.model = self.model.module
        self.np = numpy
        self.torch = torch
        convert = numpy.full(256, 4, dtype=numpy.int64)
        for i, letter in enumerate(b'ACGT'):
            convert[letter] = i
        self.loci = []
        self.taxa = set()
        self.locus_predictions = 0
        for locus in loci:
            rows = {}
            for taxon, sequence in locus.items():
                data = convert[numpy.frombuffer(sequence.encode('ascii'), dtype=numpy.uint8)]
                if (data < 4).any():
                    rows[taxon] = data
                    self.taxa.add(taxon)
            self.loci.append(rows)
        self.cached = {}
        self.n_sites = numpy.array([125, 25, 5, 1])[:, None]

    def __call__(self, names):
        if names not in self.cached:
            features = []
            for locus in self.loci:
                if all(taxon in locus for taxon in names):
                    quartet = self.np.stack([locus[taxon] for taxon in names])
                    codes = (quartet * self.n_sites).sum(axis=0)
                    features.append(self.np.bincount(codes, minlength=625) / codes.size)
            if features:
                dtype = self.torch.float32
                data = self.torch.tensor(self.np.stack(features), dtype=dtype)
                with self.torch.inference_mode():
                    scores = self.model(data)
                votes = Counter(scores.argmax(dim=1).tolist())
                self.locus_predictions += len(features)
                self.cached[names] = tuple(votes[i] for i in range(3))
            else:
                self.cached[names] = (0, 0, 0)
        return self.cached[names]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--native', required=True, help='path to pinned native checkout')
    parser.add_argument('--alignment', type=Path, nargs='+', required=True, help='one aligned FASTA per locus')
    parser.add_argument('--seed', type=int, help='optional random seed for the taxon order')
    parser.add_argument('--trace', type=Path, help='optional JSON query audit path')
    parser.add_argument('--threads', type=int, default=1, help='PyTorch CPU threads')
    args = parser.parse_args()
    voter = NativeVotes(args.native, [read_fasta(locus) for locus in args.alignment], args.threads)
    order = sorted(voter.taxa)
    if args.seed is not None:
        Random(args.seed).shuffle(order)
    graph, names, trace = grow_tree(order, voter)
    if args.trace:
        stats = {'order': order, 'queries': trace, 'locus_predictions': voter.locus_predictions,
                 'unobserved_queries': sum(not sum(votes) for votes in voter.cached.values())}
        args.trace.write_text(json.dumps(stats, indent=2) + '\n')
    print(newick(graph, names))


if __name__ == '__main__':
    main()
