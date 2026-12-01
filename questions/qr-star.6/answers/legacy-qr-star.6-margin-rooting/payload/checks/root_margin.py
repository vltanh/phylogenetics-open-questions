#!/usr/bin/env python3
"""Root a supplied unrooted species tree with the positive-margin maximum cost.

Usage:
  python checks/root_margin.py --species species.nwk --genes genes.nwk --delta .05

The files contain one species tree and one or more complete gene trees in Newick
format. Branch lengths and internal labels are accepted and ignored. All trees
must be binary after suppression of a possible degree-two root, have the same
unique taxon labels, and have at least five taxa. A quoted Newick label may contain
spaces, punctuation, and doubled single quotes. Bracket comments are ignored.

The deterministic quintet family has at most n-2 members and meets all three
incident components at every internal species vertex. Frequencies use the ADR
15-topology convention in tables.json. No branch-length estimates or separate
rooted-shape classifier enter the score. All numerically equal minimizers are
reported; the first is selected deterministically when the finite guarantee does
not ensure uniqueness. The selected rooted topology is returned as Newick with
quoted labels and without branch lengths. This standard-library reference
implementation uses floating-point arithmetic, not a performance benchmark or a Lean-verified parser.

The default vanishing calibration uses effective_delta = delta/(m+1)^2. It gives
a statistically consistent sequence as m grows. --calibration fixed uses delta
itself for the sharper fixed-sample confidence radius; a fixed confidence level
alone is not a statistical-consistency claim.

Naive traversal costs O(m*n*Q + n^2*Q), with O(n*Q) score evaluations and O(n*Q)
stored views, where Q <= n-2. The statistical guarantee needs independence across
gene loci, not independence among restrictions of the same gene tree.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
import math
from pathlib import Path


@dataclass
class Tree:
    adjacency: dict[int, set[int]]
    labels: dict[int, str]

    @property
    def taxa(self):
        return frozenset(self.labels.values())

    def edges(self):
        return sorted((a, b) for a, ns in self.adjacency.items() for b in ns if a < b)

    def validate(self):
        if len(self.labels) < 5:
            raise ValueError('At least five taxa are required.')
        if len(self.labels) != len(self.taxa):
            raise ValueError('Taxon labels must be unique within each tree.')
        for node, neighbors in self.adjacency.items():
            expected = 1 if node in self.labels else 3
            if len(neighbors) != expected:
                raise ValueError('Every unrooted internal vertex must have degree three.')
        visited = set()
        stack = [next(iter(self.adjacency))]
        while stack:
            node = stack.pop()
            if node not in visited:
                visited.add(node)
                stack.extend(self.adjacency[node] - visited)
        if visited != self.adjacency.keys() or len(self.edges()) != len(visited)-1:
            raise ValueError('The input must be a connected acyclic tree.')


def tokens(text):
    """Tokenize Newick, preserving quoted labels and skipping bracket comments."""
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text[i] == '[':
            depth = 1
            i += 1
            while i < len(text) and depth:
                depth += (text[i] == '[') - (text[i] == ']')
                i += 1
            if depth:
                raise ValueError('Unclosed Newick comment.')
        elif text[i] in '(),:;':
            yield text[i]
            i += 1
        elif text[i] == "'":
            value = []
            i += 1
            while True:
                if i == len(text):
                    raise ValueError('Unclosed quoted Newick label.')
                if text[i] == "'":
                    i += 1
                    if i < len(text) and text[i] == "'":
                        value.append("'")
                        i += 1
                    else:
                        break
                else:
                    value.append(text[i])
                    i += 1
            yield ('label', ''.join(value))
        else:
            start = i
            while i < len(text) and not text[i].isspace() and text[i] not in '(),:;[]':
                i += 1
            if i == start:
                raise ValueError(f'Unexpected Newick character: {text[i]!r}')
            yield ('label', text[start:i])


def read_newick(text):
    data = list(tokens(text))
    pos = 0
    trees = []
    while pos < len(data):
        adjacency, labels = {}, {}

        def parse_subtree():
            nonlocal pos
            node = len(adjacency)
            adjacency[node] = set()
            if pos >= len(data):
                raise ValueError('Unexpected end of Newick tree.')
            if data[pos] == '(':
                pos += 1
                children = [parse_subtree()]
                while pos < len(data) and data[pos] == ',':
                    pos += 1
                    children.append(parse_subtree())
                if pos >= len(data) or data[pos] != ')':
                    raise ValueError('Expected closing parenthesis in Newick tree.')
                pos += 1
                if len(children) < 2:
                    raise ValueError('Unary Newick vertices are unsupported.')
                for child in children:
                    adjacency[node].add(child)
                    adjacency[child].add(node)
                if pos < len(data) and isinstance(data[pos], tuple):
                    pos += 1  # Optional internal name/support.
            elif isinstance(data[pos], tuple):
                label = data[pos][1]
                if not label:
                    raise ValueError('Empty taxon label.')
                labels[node] = label
                pos += 1
            else:
                raise ValueError(f'Expected a Newick subtree, got {data[pos]!r}.')
            if pos < len(data) and data[pos] == ':':
                pos += 1
                if pos >= len(data) or not isinstance(data[pos], tuple):
                    raise ValueError('Expected a branch length after colon.')
                try:
                    length = float(data[pos][1])
                except ValueError as exc:
                    raise ValueError('Invalid Newick branch length.') from exc
                if not math.isfinite(length) or length < 0:
                    raise ValueError('Branch lengths must be finite and nonnegative.')
                pos += 1
            return node

        root = parse_subtree()
        if pos >= len(data) or data[pos] != ';':
            raise ValueError('Each Newick tree must end with a semicolon.')
        pos += 1
        if root not in labels and len(adjacency[root]) == 2:
            a, b = sorted(adjacency.pop(root))
            adjacency[a].remove(root)
            adjacency[b].remove(root)
            adjacency[a].add(b)
            adjacency[b].add(a)
        tree = Tree(adjacency, labels)
        tree.validate()
        trees.append(tree)
    return trees


def canonical(tree):
    if isinstance(tree, int):
        return tree
    return tuple(sorted((canonical(tree[0]), canonical(tree[1])), key=repr))


def component_taxa(tree, node, blocked):
    found = set()
    stack = [(node, blocked)]
    while stack:
        current, previous = stack.pop()
        if current in tree.labels:
            found.add(tree.labels[current])
        stack.extend((child, current) for child in tree.adjacency[current] if child != previous)
    return found


def witness_quintets(tree):
    all_taxa = sorted(tree.taxa)
    selected = set()
    for vertex in sorted(tree.adjacency):
        if vertex in tree.labels:
            continue
        anchors = {min(component_taxa(tree, neighbor, vertex))
                   for neighbor in tree.adjacency[vertex]}
        assert len(anchors) == 3
        quintet = anchors | set([t for t in all_taxa if t not in anchors][:2])
        assert len(quintet) == 5
        selected.add(tuple(sorted(quintet)))
    return sorted(selected)


def rooted_view(tree, edge, quintet):
    index = {taxon: i for i, taxon in enumerate(quintet)}

    def visit(node, parent):
        if node in tree.labels:
            return index.get(tree.labels[node])
        children = [visit(child, node) for child in sorted(tree.adjacency[node]) if child != parent]
        children = [child for child in children if child is not None]
        if not children:
            return None
        if len(children) == 1:
            return children[0]
        assert len(children) == 2
        return canonical(children)

    a, b = edge
    children = [child for child in (visit(a, b), visit(b, a)) if child is not None]
    return canonical(children[0] if len(children) == 1 else children)


def outcome(tree, quintet, topology_index):
    """Prune all unused leaves, suppress degree two, then read the two cherries."""
    wanted = set(quintet)
    adjacency = {node: set(ns) for node, ns in tree.adjacency.items()}
    queue = [node for node, label in tree.labels.items() if label not in wanted]
    while queue:
        node = queue.pop()
        if node not in adjacency or len(adjacency[node]) > 1:
            continue
        for neighbor in adjacency.pop(node):
            adjacency[neighbor].remove(node)
            if len(adjacency[neighbor]) <= 1 and neighbor not in tree.labels:
                queue.append(neighbor)
    for node in list(adjacency):
        if node not in tree.labels and len(adjacency[node]) == 2:
            a, b = sorted(adjacency.pop(node))
            adjacency[a].remove(node)
            adjacency[b].remove(node)
            adjacency[a].add(b)
            adjacency[b].add(a)
    index = {taxon: i for i, taxon in enumerate(quintet)}
    cherries = []
    for node, neighbors in adjacency.items():
        if node not in tree.labels:
            leaves = [index[tree.labels[leaf]] for leaf in neighbors if leaf in tree.labels]
            if len(leaves) == 2:
                cherries.append(frozenset(leaves))
    assert len(cherries) == 2
    return topology_index[frozenset(cherries)]


def load_tables():
    data = json.loads(Path(__file__).with_name('tables.json').read_text())
    records = data['rooted_signatures']
    lookup = {canonical(row['tree']): i for i, row in enumerate(records)}
    topology_index = {frozenset(map(frozenset, pair)): i
                      for i, pair in enumerate(data['topology_cherries'])}
    for row in records:
        groups = row['classes']
        arrows = {tuple(pair) for pair in data['arrows'][row['shape']]}
        row['equal_pairs'] = [(i, j) for i in range(15) for j in range(i+1, 15)
                              if groups[i] == groups[j]]
        row['greater_pairs'] = [(i, j) for i in range(15) for j in range(15)
                                if (groups[i], groups[j]) in arrows]
    return records, lookup, topology_index


def local_score(record, frequencies, margin):
    return max([0.0] + [abs(frequencies[i]-frequencies[j]) for i, j in record['equal_pairs']]
               + [margin+frequencies[j]-frequencies[i] for i, j in record['greater_pairs']])


def edge_split(tree, edge):
    left = tuple(sorted(component_taxa(tree, edge[0], edge[1])))
    right = tuple(sorted(tree.taxa-set(left)))
    return sorted((left, right))


def rooted_newick(tree, edge):
    """Orient the complete input topology away from the chosen root edge.

    Every taxon label is quoted and escaped. Input branch lengths and internal
    labels were deliberately discarded; this output contains topology only.
    """
    def descend(node, parent):
        if node in tree.labels:
            return "'" + tree.labels[node].replace("'", "''") + "'"
        children = sorted(descend(child, node) for child in tree.adjacency[node] if child != parent)
        return '(' + ','.join(children) + ')'

    a, b = edge
    return '(' + ','.join(sorted([descend(a, b), descend(b, a)])) + ');'


def root_from_genes(species, genes, delta=0.05, calibration='vanishing'):
    if not genes:
        raise ValueError('At least one gene tree is required.')
    if not 0 < delta < 1:
        raise ValueError('delta must lie strictly between zero and one.')
    if calibration not in ('vanishing', 'fixed'):
        raise ValueError('calibration must be vanishing or fixed.')
    if any(gene.taxa != species.taxa for gene in genes):
        raise ValueError('Every gene tree must have exactly the species-tree taxa.')
    records, lookup, topology_index = load_tables()
    quintets = witness_quintets(species)
    counts = [Counter(outcome(gene, quintet, topology_index) for gene in genes) for quintet in quintets]
    frequencies = [[count.get(i, 0)/len(genes) for i in range(15)] for count in counts]
    effective_delta = delta/(len(genes)+1)**2 if calibration == 'vanishing' else delta
    log_term = math.log(30*len(quintets)) - math.log(delta)
    if calibration == 'vanishing':
        log_term += 2*math.log(len(genes)+1)
    error = math.sqrt(log_term/(2*len(genes)))
    margin = 5*error
    candidates = []
    views = []
    for edge in species.edges():
        view = [lookup[rooted_view(species, edge, quintet)] for quintet in quintets]
        views.append(tuple(view))
        score = max(local_score(records[root], freq, margin) for root, freq in zip(view, frequencies))
        candidates.append({'edge': list(edge), 'split': edge_split(species, edge), 'score': score})
    assert len(set(views)) == len(views), 'The constructed quintets must identify every root edge.'
    candidates.sort(key=lambda row: (row['score'], row['split']))
    best = candidates[0]['score']
    minimizers = [row for row in candidates if row['score'] == best]
    return {'taxa': len(species.taxa), 'loci': len(genes), 'quintet_count': len(quintets),
            'quintets': quintets, 'delta': delta, 'effective_delta': effective_delta,
            'calibration': calibration, 'coordinate_radius': error, 'margin': margin,
            'conditional_guarantee': 'Under the stated MSC and iid-locus assumptions, if the '
              'smallest required true quintet probability gap is at least margin, the unique '
              'true root is returned with probability at least 1-effective_delta. '
              'Vanishing calibration is consistent as the number of loci grows.',
            'selected_root': minimizers[0], 'minimizers': minimizers,
            'rooted_topology_newick': rooted_newick(species, minimizers[0]['edge']),
            'candidate_scores': candidates, 'counts_in_adr_order':
              [[count.get(i, 0) for i in range(15)] for count in counts]}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--species', type=Path, required=True)
    parser.add_argument('--genes', type=Path, required=True)
    parser.add_argument('--delta', type=float, default=0.05)
    parser.add_argument('--calibration', choices=['vanishing', 'fixed'], default='vanishing')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    try:
        species = read_newick(args.species.read_text())
        if len(species) != 1:
            raise ValueError('The species file must contain exactly one tree.')
        result = root_from_genes(species[0], read_newick(args.genes.read_text()), args.delta,
                                 args.calibration)
    except (ValueError, OSError, RecursionError) as exc:
        parser.error(str(exc))
    output = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end='')


if __name__ == '__main__':
    main()
