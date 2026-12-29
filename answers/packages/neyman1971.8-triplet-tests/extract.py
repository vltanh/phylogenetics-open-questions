"""Extract aggregate observations from the cited UniProtKB FASTA records."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

TAXA = ('HORSE', 'PANTR', 'MACMU')
LABELS = ('A', 'C', 'M')
ACCESSIONS = {'HBA': [('P01958', 2), ('P69907', 2), ('P63108', 2)],
              'HBB': [('P02062', 1), ('P68873', 2), ('P02026', 1)]}


def read(folder, g, j):
    acc, version = ACCESSIONS[g][j]
    key = g + '_' + TAXA[j]
    path = folder / (key + '.fasta')
    if not path.is_file():
        path = folder / (acc + '.fasta')
    head, *body = path.read_text().splitlines()
    assert head.startswith(f'>sp|{acc}|{key} ') and head.endswith(f' SV={version}')
    raw = ''.join(body)
    chain = raw.removeprefix('M')
    assert chain.startswith('V') and len(chain) == {'HBA': 141, 'HBB': 146}[g]
    assert set(chain) <= set('ARNDCQEGHILKMFPSTWYV')
    return chain, dict(id=acc, version=version, initiator=raw.startswith('M'),
                       sha256=sha256(raw.encode()).hexdigest())


def aggregate(folder):
    out = {}
    for g in ACCESSIONS:
        seq, docs = zip(*(read(folder, g, i) for i in range(3)))
        sites = list(zip(*seq, strict=True))
        eq = Counter(4 if a == c == m else 1 if c == m else 2 if a == m else 3 if a == c else 0
                     for a, c, m in sites)
        table = {}
        for i, j in ((0, 1), (0, 2), (1, 2)):
            name = LABELS[i] + LABELS[j]
            table[name] = dict(sorted(Counter(''.join(sorted((r[i], r[j]))) for r in sites).items()))
        out[g] = dict(records=dict(zip(LABELS, docs)), counts=[eq[i] for i in range(5)],
                      pairs=table)
    return out


if __name__ == '__main__':
    data = aggregate(Path(sys.argv[1]))
    assert data == json.loads(Path(__file__).with_name('observations.json').read_text())
    print('Source identities, equality counts and pair tables agree.')
