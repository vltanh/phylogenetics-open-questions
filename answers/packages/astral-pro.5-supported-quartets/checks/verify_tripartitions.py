"""Compare implicit weights with original explicit quartet witnesses."""

from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from supported import displayed_pairing, distance_table, split_key, weighted_quartets
from tripartitions import SupportedTripartitions


def binary_tree(leaves, rng, prefix):
    current = list(leaves)
    children = {}
    while len(current) > 1:
        first = current.pop(rng.randrange(len(current)))
        second = current.pop(rng.randrange(len(current)))
        root = f"{prefix}@{len(children)}"
        children[root] = first,second
        current.append(root)
    return current[0], children


def edge_list(children):
    return [(a,b) for a in children for b in children[a]]


def contracted_tree(children, copies, rng, eligible=None):
    mapped = {node:node for node in children}
    for a,b in edge_list(children):
        if b in children and (eligible is None or (a in eligible and b in eligible)) and rng.random() < .6:
            first, second = mapped[a],mapped[b]
            mapped = {key:first if value == second else value for key,value in mapped.items()}
    edges = []
    for a,b in edge_list(children):
        x,y = mapped[a],mapped.get(b,b)
        if x != y:
            edges.append((x,y))
    assert set(copies) <= {node for e in edges for node in e}
    return edges


def neighbors(edges):
    adjacent = {}
    for a,b in edges:
        adjacent.setdefault(a,[]).append(b)
        adjacent.setdefault(b,[]).append(a)
    return adjacent


def incident_species(adjacent, side, parent, leaves):
    result = set()
    pending = [(side,parent)]
    while pending:
        node, prev = pending.pop()
        if node in leaves:
            result.add(node)
        pending.extend((neighbor,node) for neighbor in adjacent[node] if neighbor != prev)
    return result


def candidate_parts(edges, leaves):
    adjacent = neighbors(edges)
    for node, branches in adjacent.items():
        if len(branches) == 3:
            yield [incident_species(adjacent,b,node,leaves) for b in branches]


def tagged_nodes(children, species, rng):
    labels = {c:{s} for c,s in species.items()}
    tags = set()
    for node,(a,b) in children.items():
        if not labels[a] & labels[b] and rng.random() < .85:
            tags.add(node)
        labels[node] = labels[a] | labels[b]
    return tags


def marked_copy_splits(edges, copies):
    adj = neighbors(edges)
    result = set()
    for a,b in edges:
        left = frozenset(incident_species(adj,a,b,copies))
        result.add(frozenset((left,frozenset(copies-left))))
    return result


def check_fixed_witness_collision():
    root = 'root'
    children = {
        'root': ('left','right'), 'left':('near','a2'),
        'near':('a1','b'), 'right':('c','d'),
    }
    species = {'a1':'A','a2':'A','b':'B','c':'C','d':'D'}
    edges = [('root','near'),('root','a2'),('root','c'),('root','d'),
             ('near','a1'),('near','b')]
    exact = weighted_quartets(edges,root,children,species,{root})
    result = SupportedTripartitions(edges,root,children,species,{root})
    assert exact == {(('A','B'),('C','D')):1}
    assert sum(result.tripartition_weight(p) for p in
               (({'A','B'},{'C'},{'D'}),({'C','D'},{'A'},{'B'}))) == 1
    star = [('root',copy) for copy in species]
    no_support = SupportedTripartitions(star,root,children,species,{root})
    assert no_support.tripartition_weight(({'A','B'},{'C'},{'D'})) == 0


def check_random():
    rng = Random(61)
    compared = 0
    for trial in range(440):
        taxa = 4+rng.randrange(6)
        copies = [f'g{i:02d}' for i in range(taxa + rng.randrange(7))]
        labels = [f's{i:02d}' for i in range(taxa)]
        species = dict(zip(copies, labels + rng.choices(labels,k=len(copies)-taxa)))
        rng.shuffle(labels)
        root,children = binary_tree(copies,rng,'g')
        tags = tagged_nodes(children,species,rng)
        edges = edge_list(children) if trial % 3 == 0 else contracted_tree(children,copies,rng)
        scorer = SupportedTripartitions(edges,root,children,species,tags)
        original_splits = marked_copy_splits(edges,set(copies))
        adj = neighbors(edge_list(children))
        assert all(scorer.retained[b] == (
            frozenset((side := frozenset(incident_species(adj,b,a,copies)),frozenset(copies)-side))
            in original_splits
        ) for a,b in edge_list(children))
        exact = weighted_quartets(edges,root,children,species,tags)
        for _ in range(4):
            _, cand = binary_tree(labels,rng,'s')
            sedges = edge_list(cand)
            distances = distance_table(sedges,labels)
            total = sum(
                w for split,w in exact.items()
                if split_key(*displayed_pairing(distances,split[0]+split[1])) == split
            )
            implicit = sum(scorer.tripartition_weight(p) for p in candidate_parts(sedges,set(labels)))
            assert implicit == total, (trial, total, implicit)
            compared += 1
    return compared


def check_large_compressed():
    # At each anchor the two children have disjoint species in this tree.
    # Repeated copies at the tips include 48 gene copies of every species.
    n = 80
    rng = Random(19)
    names = [str(i) for i in range(n)]
    children = {}
    copies = {}
    for i,s in enumerate(names):
        leaves = [f'{s}:{j}' for j in range(48)]
        copies.update({copy:s for copy in leaves})
        root, subtree = binary_tree(leaves,rng,i)
        children.update(subtree)
        children[('tag',s)] = children.pop(root)
    root, species_children = binary_tree([('tag',s) for s in names],rng,'s')
    children.update(species_children)
    edges = contracted_tree(children,copies,rng,set(species_children))
    scorer = SupportedTripartitions(edges,root,children,copies,species_children)
    assert not all(scorer.retained.values())
    weight = scorer.tripartition_weight((names[:20],names[20:40],names[40:]))
    assert weight >= 0 and len(scorer.anchors) > 0
    return len(copies)


if __name__ == "__main__":
    check_fixed_witness_collision()
    print(check_random(), 'full candidate-tree scores agree with explicit copy witnesses')
    print(check_large_compressed(), 'gene copies scored without enumerating copy quartets')
