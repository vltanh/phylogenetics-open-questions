"""Recompute paired homology counts from the study project's alignment files."""
import argparse
import csv
from collections import Counter
import hashlib
import io
from pathlib import Path
import tarfile
import urllib.request

REV = "b90ebced78df90e6624402a4c304542b1196e755"
DATABASES = ("BAliBase", "Homstrad", "MattBench", "Sisyphus")
PREFIX = 'EasyMethodsRunningScripts/'
REF = 'Datasets/SampledAndRenamed/AminoAcids/'
EST = 'ProcessedData/BPAlns/AminoAcids/'
TAB = 'BashScripts/General/'


def table(content):
    rows = list(csv.reader(io.StringIO(content.decode())))
    assert rows[0][0] == 'Statistics'
    assert len(set(rows[0])) == len(rows[0])
    assert all(len(r) == len(rows[0]) for r in rows)
    return {key: {r[0]: r[j] for r in rows[1:]} for j, key in enumerate(rows[0]) if j}


def parse(content):
    rows = {}
    for line in content.decode().splitlines():
        line = line.strip()
        if line.startswith('>'):
            name = line[1:].split()[0]
            assert name not in rows
            rows[name] = ''
        elif line:
            rows[name] += line.upper()
    assert len(set(map(len, rows.values()))) == 1
    return rows


def ungapped(row):
    return ''.join(x for x in row if x not in '.-')


def positions(row):
    return [i for i, c in enumerate(row) if c not in '.-']


def choose2(values):
    return sum(t*(t-1)//2 for t in values)


def counts(ref, pd, ma):
    assert ref.keys() == pd.keys() == ma.keys()
    totals = [Counter() for _ in range(3)]
    both, pd_hits, ma_hits = Counter(), Counter(), Counter()
    for name in ref:
        rows = [record[name] for record in (ref, pd, ma)]
        assert len(set(map(ungapped, rows))) == 1, (name, [ungapped(r)[:50] for r in rows])
        cols = [positions(row) for row in rows]
        for counter, indices in zip(totals, cols):
            counter.update(indices)
        for i, j, k in zip(*cols):
            both[i, j, k] += 1
            pd_hits[i, j] += 1
            ma_hits[i, k] += 1
    return ([len(c) for c in totals] +
            [choose2(c.values()) for c in totals+[pd_hits, ma_hits, both]])


def records(read):
    for db in DATABASES:
        pd, ma, tc = [table(read(TAB+db+'/'+f+'.csv')) for f in ('BPPD', 'BPMAP', 'TCoffee')]
        for key in sorted(pd.keys() & ma.keys() & tc.keys()):
            size = int(float(pd[key]['Number of Sequences']))
            if not 4 <= size <= 25:
                continue
            names = [REF+db+'/'+key+'.faa']+[EST+db+'/Alignments/'+method+'/'+key+'.faa'
                                             for method in ('PD', 'MAP')]
            ref, a, b = map(lambda path: parse(read(path)), names)
            assert len(ref) == size
            result = counts(ref, a, b)
            lr, la, lb, r, p, m, hp, hm, hb = result
            assert r and m and 0 <= hb <= min(hp, hm) and hp+hm-hb <= r
            raw = [len(next(iter(x.values()))) for x in (ref, a, b)]
            for row, length, prec, rec in ((pd[key], raw[1], hp/p if p else 0, hp/r), (ma[key], raw[2], hm/m, hm/r)):
                for metric, observed in [('1-SPFP', prec), ('1-SPFN', rec),
                                         ('Compression', length/raw[0])]:
                    given = float(row[metric])
                    assert abs(observed-given) < 1e-8, (db, key, metric, observed, given)
            yield [db, key, size] + result + raw


COLUMNS = "database id taxa Lr Lp Lm r p m hp hm hb rawR rawP rawM".split()
DIR = Path(__file__).resolve().parent


def fetch():
    items = {}
    url = 'https://codeload.github.com/ehsansaleh/msaevaluation/tar.gz/'+REV
    with urllib.request.urlopen(url, timeout=180) as stream:
        with tarfile.open(fileobj=stream, mode='r|gz') as archive:
            for f in archive:
                path = f.name.partition('/')[2]
                if path.startswith('MikesThoroughFiles/'):
                    break
                if f.isfile() and path.startswith(PREFIX):
                    key = path[len(PREFIX):]
                    if ((key.startswith((REF, EST)) and key.endswith(('.faa', '.name_map', 'BAliBase_Name_Maps.zip'))) or
                        (key.startswith(TAB) and key.endswith(('/BPPD.csv','/BPMAP.csv','/TCoffee.csv')))):
                        assert key not in items
                        items[key] = archive.extractfile(f).read()
    return items.__getitem__


def reproduce(read):
    digest = hashlib.sha256()

    def checked(path):
        content = read(path)
        digest.update(path.encode()+b'\0'+hashlib.sha256(content).digest())
        return content

    rows = list(records(checked))
    return ('# '+REV+' '+digest.hexdigest()+'\n' +
            '\t'.join(COLUMNS)+'\n'+''.join('\t'.join(map(str, row))+'\n' for row in rows))


def validate(line):
    db, key, *fields = line.split('\t')
    n, lr, lp, lm, r, p, m, hp, hm, hb, ar, ap, am = map(int, fields)
    assert db in DATABASES and 4 <= n <= 25 and r and m
    assert 0 <= hb <= min(hp, hm) and hp+hm-hb <= r and hp <= p and hm <= m
    assert lr == ar and lp == ap and 0 < lm <= am
    return (db, key, [hp/r, hp/p if p else 0, lp/lr, hm/r, hm/m, lm/lr, am/lr,
                      (hm-hb)/r, (hp-hb)/r, (r-hp-hm+hb)/r, (hm-hp)/r], p, lm < am)


def describe(data):
    from statistics import fmean
    names = 'PDrec PDprec PDlen MAPrec MAPprec MAPlen MAPraw MAonly PDonly neither deltaRec'.split()
    print(*names)
    for db in [*DATABASES, 'all', 'nonempty']:
        sel = [r for r in data if r[0] == db or db == 'all' or (db == 'nonempty' and r[3])]
        means = list(map(fmean, zip(*(r[2] for r in sel))))
        print(db, len(sel), *[round(x,7) for x in means], 'gap',round(means[1]-means[0],7),
              round(means[4]-means[3],7))
    print('PD without pairs', [(r[0],r[1]) for r in data if not r[3]])
    print('MAP with empty columns', sum(r[4] for r in data))
    for name, col in zip(names, zip(*(r[2] for r in data))):
        leave = [(sum(col)-x)/(len(col)-1) for row,x in zip(data,col) if row[0]=='BAliBase']
        print(name, 'omit any BAliBase family', min(leave), max(leave))


def main():
    args = argparse.ArgumentParser()
    group = args.add_mutually_exclusive_group()
    group.add_argument('--root', type=Path, help='local checkout of the study project')
    group.add_argument('--fetch', action='store_true', help='stream the pinned project archive')
    opts = args.parse_args()
    saved = (DIR/'paired.tsv').read_text()
    if opts.fetch or opts.root:
        read = fetch() if opts.fetch else lambda name: (opts.root/PREFIX/name).read_bytes()
        assert saved == reproduce(read)
    head, cols, *rows = saved.splitlines()
    assert head.split()[1] == REV and cols.split() == COLUMNS
    data = list(map(validate, rows))
    assert len(set(r[:2] for r in data)) == len(data)
    describe(data)


if __name__ == '__main__':
    main()
