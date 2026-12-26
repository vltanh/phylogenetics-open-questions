"""Cross-check missing reference edges with explicit unrooted insertions."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json
import sys

import dendropy
from dendropy.calculate.treecompare import false_positives_and_negatives as errors
from heldout import input_data

DATA, RESULTS = map(Path, sys.argv[1:])


def check_tree(tree, names):
    assert tree.is_rooted is False
    assert tree.seed_node.num_child_nodes() == 3
    assert {node.taxon.label for node in tree.leaf_node_iter()} == names
    assert sum(1 for _ in tree.leaf_node_iter()) == len(names)
    assert all(node.num_child_nodes() == 2 for node in tree.internal_nodes()
               if node is not tree.seed_node)


def extract(source, names):
    tree = source.extract_tree_with_taxa_labels(names)
    if tree.seed_node.num_child_nodes() == 2:
        tree.deroot()
    check_tree(tree, names)
    return tree


def graft_count(tree, edge_number, q, target):
    edge = tree.edge_index[edge_number]
    assert edge.edge_number == edge_number
    u, v = edge.tail_node, edge.head_node
    assert v.parent_node is u
    u.remove_child(v)
    joint = u.new_child()
    joint.add_child(v)
    joint.new_child(taxon=q)
    assert tree.find_node_with_taxon(lambda x: x is q) is not None
    fp, fn = errors(target, tree)
    assert fp == fn
    joint.remove_child(v)
    u.remove_child(joint)
    u.add_child(v)
    assert tree.edge_index[edge_number].head_node is v
    return fn


def inspect(n, pool, held, tns, ref, inferred):
    raw = json.loads((RESULTS / f'{n}.json').read_text())
    expected = json.loads((RESULTS / f'delta{n}.json').read_text())
    saved = json.loads(Path(__file__).with_name("heldout.json").read_text())
    assert expected == saved[str(n)]
    names = set(pool[:n])
    assert not names.intersection(held)
    assert set(raw['stock']) == set(raw['stride']) == set(expected['queries']) == held
    obs = dendropy.Tree.get(data=raw['tree'], schema='newick', taxon_namespace=tns,
                            rooting='force-unrooted', is_parse_jplace_tokens=True)
    check_tree(obs, names)
    assert all(z.edge_number == i for i, z in enumerate(obs.edge_index))
    assert set(obs.edge_index) == {e for e in obs.edges() if e.tail_node is not None}
    assert len(obs.edge_index) == 2*n - 3
    backbone = extract(ref, names)
    assert errors(extract(inferred, names), obs) == (0, 0)
    assert errors(backbone, obs) == (0, 0)
    assert expected['backbone_fn'] == 0
    targets = extract(ref, names.union(held))
    checked = {}
    for label in sorted(held):
        query = tns.get_taxon(label=label)
        target = extract(targets, names | {label})
        values = {}
        for build in ('stock', 'stride'):
            index = raw[build][label]['edge']
            loss = graft_count(obs, index, query, target)
            assert expected['queries'][label][build] == dict(edge=index, delta=loss), (
                label, build, index, loss, expected['queries'][label][build])
            values[build] = loss
        checked[label] = (values['stock'], values['stride'])
    assert errors(backbone, obs) == (0, 0)
    for build, vals in zip(('stock', 'stride'), zip(*checked.values())):
        print(n, build, 'sum', sum(vals), 'average', sum(vals)/len(vals),
              'histogram', sorted(Counter(vals).items()), flush=True)
    print(n, 'edge changed', sum(raw['stock'][l]['edge'] != raw['stride'][l]['edge'] for l in held),
          'better', sum(b < a for a,b in checked.values()),
          'worse', sum(b > a for a,b in checked.values()),
          'same', sum(b == a for a,b in checked.values()), flush=True)


def main():
    seqs, frags, pool = input_data(DATA)
    assert sha256((DATA/'ref10000.tre').read_bytes()).hexdigest() == (
        '4ebd5e75ed608ef0c507e32524dea13ddf029403b4dc7142b6fa42f6c163a171')
    assert len(frags) == 64 and set(frags).isdisjoint(pool)
    for label, s in frags.items():
        assert len(s.replace('-', '')) == 150 and set(s) <= set('ACGT-')
        assert len(s) == len(seqs[label])
        assert all(x == '-' or x == y for x,y in zip(s,seqs[label]))
    tns = dendropy.TaxonNamespace(pool + list(frags))
    kwargs = dict(schema='newick', taxon_namespace=tns, rooting='force-unrooted')
    ref = dendropy.Tree.get(path=str(DATA / 'ref10000.tre'), **kwargs)
    inferred = dendropy.Tree.get(path=str(DATA / 'ref10000.fasttree.tre'), **kwargs)
    assert ref.seed_node.num_child_nodes() == 2
    ref.deroot()
    check_tree(ref, set(seqs))
    check_tree(inferred, set(seqs))
    print('Full reference vs FastTree split differences', errors(ref, inferred), flush=True)
    for n in (2000, 2001, 5000):
        inspect(n, pool, set(frags), tns, ref, inferred)


if __name__ == '__main__':
    main()
