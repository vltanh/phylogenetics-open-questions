"""Rooting on the public S201 archive from the ASTRAL-III study."""
import csv
import hashlib
from io import BytesIO
import os
from pathlib import Path
from random import Random
import sys
import tarfile
from tempfile import TemporaryDirectory
from concurrent.futures import ProcessPoolExecutor

from benchmark import clades, qr
from rooting import adjacency, parse_species, root_from_newick
from treeswift import read_tree_newick


def trials(archive):
    with archive.open('rb') as f:
        assert hashlib.file_digest(f, 'sha256').hexdigest() == (
            '99e140fa688cc418edd326b93d425fe9c187f92e1e9703cccb3978724749539d')
    with tarfile.open(archive) as all_files:
        def records(block, suffix):
            payload = all_files.extractfile(f'ASTRALIII-paper-{block}.tar.gz')
            with tarfile.open(fileobj=BytesIO(payload.read())) as folder:
                for item in folder:
                    if item.isfile() and item.name.endswith('/'+suffix):
                        yield item.name.rsplit('/', 1)[0], folder.extractfile(item).read().decode()
        trees = dict(records('truespeciestree', 's_tree.trees'))
        for key, genes in records('estimatedgenetrees', 'estimatedgenetre'):
            yield key, trees.pop(key).strip(), genes.splitlines()[:50]
        assert not trees


def trial(job):
    key, truth, genes = job
    assert len(genes) == 50
    n = 201
    model, rep = key.split('/')
    rng = Random(key)
    labels = [f'T{i:03}' for i in range(n)]
    rng.shuffle(labels)

    def relabel(text):
        t = read_tree_newick(text)
        for v in t.traverse_preorder():
            v.label = labels[int(v.label)] if v.is_leaf() else None
        t.is_rooted = False
        return t.newick()

    reference = relabel(truth)
    names, edges = parse_species(reference)
    assert len(names) == n
    graph = adjacency(edges)
    def canonical(u, v):
        if u >= 0:
            return names[u]
        children = sorted(canonical(w, u) for w in graph[u] if w != v)
        return '(' + ','.join(children) + ')'
    S = '(' + names[0] + ',' + canonical(next(iter(graph[0])), 0) + ');'
    G = [relabel(g) for g in genes]
    ref = clades(reference, n)
    with TemporaryDirectory(dir=os.environ.get('TMPDIR', '.')) as folder:
        baseline = qr(S, G, Path(folder), 1234+int(rep), n)
    proposed = root_from_newick(S, G)
    return [model, int(rep), len(ref-clades(baseline, n)), len(ref-clades(proposed, n))]


if __name__ == '__main__':
    if os.environ.get('PYTHONHASHSEED') != '0':
        raise ValueError('Set PYTHONHASHSEED=0 for deterministic QR sampling')
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['model', 'replicate', 'qrstar', 'pooled'])
    with ProcessPoolExecutor(int(sys.argv[2])) as pool:
        for row in pool.map(trial, trials(Path(sys.argv[1])), buffersize=12):
            writer.writerow(row)
            sys.stdout.flush()
