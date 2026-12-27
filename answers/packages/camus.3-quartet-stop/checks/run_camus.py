"""Replay the default CAMUS stopping path on the same coalescent trees."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from itertools import product
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from networks import (TAXA, FULL, LEAVES, GRAFTS, CHILDREN, EDGES, TRIALS,
                      TIMES, BASE_CLUSTERS, BASE_Q, gene, quartets, extras, SAVED as FITS)


def newick(tree, u=FULL):
    if u in LEAVES:
        return TAXA[u.bit_length()-1]
    return '('+','.join(newick(tree, v) for v in tree[u])+')'


TREE = newick(CHILDREN)+';'


def displayed(text, count):
    """Resolve both incoming edges at each hybrid in extended Newick."""
    tags = {}
    pos = 0

    def read():
        nonlocal pos
        if text[pos] == '(':
            kids = []
            while text[pos] in '(,':
                pos += 1
                kids.append(read())
            assert text[pos] == ')'
            pos += 1
            if text[pos] != '#':
                return tuple(kids)
            assert len(kids) == 1
            name = read()
            assert name.startswith('#H') and name not in tags
            tags[name] = kids[0]
            return (name,)
        leaf = re.match(r'[A-L]|#H[0-9]+', text[pos:])[0]
        pos += len(leaf)
        return leaf

    root = read()
    assert text[pos:] == ';' and len(tags) == count
    assert all(text.count(tag) == 2 for tag in tags)
    union = set()
    anchor = False
    for selection in product((0, 1), repeat=count):
        choose = dict(zip(tags, selection, strict=True))
        clusters = set()

        def resolve(node):
            if isinstance(node, str):
                if node.startswith('#'):
                    return resolve(tags[node]) if choose[node] else 0
                return 1 << TAXA.index(node)
            if len(node) == 1:
                return 0 if choose[node[0]] else resolve(tags[node[0]])
            left, right = map(resolve, node)
            assert not left & right
            mask = left | right
            if 1 < mask.bit_count() < len(TAXA):
                clusters.add(mask)
            return mask

        assert resolve(root) == FULL
        assert len(clusters) == len(TAXA)-2
        anchor |= clusters == BASE_CLUSTERS
        union.update(clusters)
    assert anchor
    return quartets(union) - BASE_Q, union - BASE_CLUSTERS


def case_run(args):
    case, binary, directory = args
    k, fifths, rep = case
    seed = 14750000+TRIALS.index(case)
    rng = random.Random(seed)
    with TemporaryDirectory(dir=directory) as w:
        out = []
        tree, genes = Path(w)/'base', Path(w)/'genes'
        tree.write_text(TREE+'\n')
        previous = 0
        for n in TIMES:
            with genes.open('a') as f:
                for _ in range(previous, n):
                    f.write(newick(gene(k, fifths/5, rng))+';\n')
            previous = n
            result = subprocess.run([binary, '-o', str(n), '-n', '1', '-q', '2', '-t', '0.5',
                                     tree, genes], cwd=w, capture_output=True, check=True, text=True)
            rows = list(csv.reader(result.stdout.splitlines()))[1:]
            assert rows[0][2] == TREE
            assert [int(row[0]) for row in rows] == list(range(len(rows)))
            out.append([k, fifths, rep, seed, n, int(rows[-1][0]), rows[-1][2]])
        return out


def summarize(rows):
    counts = {}
    expect = [(case, n) for case in TRIALS for n in TIMES]
    for ((k, g, j), n), row in zip(expect, rows, strict=True):
        assert tuple(map(int, row[:5])) == (k, g, j, 14750000+TRIALS.index((k,g,j)), n)
        true_q, true_c = extras([EDGES.index((c,a)) for a,b,c,d in GRAFTS[:k]])
        fit = int(row[5])
        q, c = displayed(row[6], fit)
        totals = counts.setdefault((k,g,n), [0]*5)
        for i, val in enumerate([fit == k, fit > k, q == true_q, c == true_c, len(c ^ true_c)]):
            totals[i] += val
    for key, values in counts.items():
        print(*key, *values)
    return counts


HEAD = 'k fifths rep seed loci budget network'.split()
SAVED = Path(__file__).with_name('camus.csv')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--camus', type=Path)
    parser.add_argument('--work', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    if args.camus or args.work:
        if not (args.camus and args.work):
            parser.error('supply --camus and --work together')
        binary = args.camus.resolve(strict=True)
        folder = args.work.resolve()
        folder.mkdir(parents=True)
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            results = pool.map(case_run, [(case, binary, folder) for case in TRIALS])
            with (folder / 'camus.csv').open('x') as out:
                writer = csv.writer(out, lineterminator='\n')
                writer.writerow(HEAD)
                for batch in results:
                    writer.writerows(batch)
        with (folder / 'camus.csv').open() as fp:
            replay = list(csv.reader(fp))[1:]
            summarize(replay)
    with SAVED.open() as fp:
        reader = csv.reader(fp)
        assert next(reader) == HEAD
        saved = list(reader)
        summarize(saved)
    if args.camus:
        assert saved == replay, 'The regenerated CAMUS networks differ from the recorded fits'
    with FITS.open() as fp:
        fits = [row for row in csv.reader(fp) if row[5] == 'default']
    for row, fit in zip(saved, fits, strict=True):
        assert row[:5] == fit[:5] and row[5] == fit[8]


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run with assertions enabled')
    main()
