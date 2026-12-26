"""Certify incompatible reference misses across records for the same sequence pair."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
import hashlib
import io
from itertools import combinations
from zipfile import ZipFile

from benchmark import DIR, EST, PREFIX, REF, Path, fetch, parse, positions, ungapped


def links(x, y):
    first = dict(zip(positions(x), range(len(x))))
    return {(first[j], i) for i, j in enumerate(positions(y)) if j in first}


def bound(tokens):
    # Within each x process larger y first. Occurrences of the same link can
    # all belong to one chain, ordered by their serial number.
    top, ranks = [], defaultdict(list)
    for (x, y), w in sorted(Counter(tokens).items(), key=lambda t: (t[0][0], -t[0][1])):
        for serial in range(w):
            key = (y, serial)
            k = bisect_left(top, key)
            if k == len(top):
                top.append(key)
            else:
                top[k] = key
            ranks[k].append((x, y))
    assert len(ranks) == len(top) and sum(map(len, ranks.values())) == len(tokens)
    for group in ranks.values():
        for (a, b), (c, d) in combinations(group, 2):
            assert (a, b) != (c, d) and (a-c)*(b-d) <= 0
    return len(tokens)-len(top)


def cases():
    for line in (DIR/'paired.tsv').read_text().splitlines()[2:]:
        db, key, *cols = line.split()
        yield (db, key), tuple(map(int, cols))


def reproduce(read):
    digest = hashlib.sha256()

    def load(path):
        data = read(path)
        digest.update(path.encode()+b'\0'+hashlib.sha256(data).digest())
        return data

    names = ZipFile(io.BytesIO(load(REF+'BAliBase/BAliBase_Name_Maps.zip')))
    groups = defaultdict(list)
    for (db, key), fields in cases():
        ref = parse(load(REF+db+'/'+key+'.faa'))
        pd = parse(load(EST+db+'/Alignments/PD/'+key+'.faa'))
        f = key+'.name_map'
        src = names.read(f) if db == 'BAliBase' else load(REF+db+'/'+f)
        ids = {s.split()[-1]: s.rsplit(None, 1)[0] for s in src.decode().splitlines() if s.strip()}
        assert ids.keys() == ref.keys() == pd.keys()
        rows = {(ids[k], ungapped(ref[k])): k for k in ref}
        assert len(rows) == len(ref) == fields[0]
        assert all(ungapped(ref[k]) == ungapped(pd[k]) for k in rows.values())
        for x, y in combinations(sorted(rows), 2):
            u, v = rows[x], rows[y]
            groups[db, x, y].append((key, ref[u], ref[v], pd[u], pd[v]))
    out = ['# '+digest.hexdigest(), 'db\tfamilies\tgeneric\tlinks\tmissed\tconflicts']
    for (db, x, y), records in sorted(groups.items()):
        if len(records) <= 1:
            continue
        total, misses = 0, []
        for key, a, b, c, d in records:
            pairs = links(a, b)
            total += len(pairs)
            misses.extend(pairs-links(c, d))
        generic = any(row[0].lower().startswith('seq') for row in (x, y))
        fields = [db, ','.join(t[0] for t in records), int(generic), total, len(misses), bound(misses)]
        out.append('\t'.join(map(str, fields)))
    return '\n'.join(out)+'\n'


def describe(saved):
    data = dict(cases())
    scores, affected = defaultdict(Counter), Counter()
    for line in saved.splitlines()[2:]:
        db, keys, generic, r, m, c = line.split()
        r, m, c = int(r), int(m), int(c)
        keys = keys.split(',')
        assert 0 <= c <= m <= r and len(set(keys)) == len(keys) > 1
        v = Counter(links=r, misses=m, forced=c)
        scores[db].update(v)
        scores['all'].update(v)
        if generic == '0':
            scores['exclude seq'].update(v)
        for key in keys:
            assert (db, key) in data
            if db == 'BAliBase':
                affected[key] += c
    for name, counts in scores.items():
        print(name, dict(counts), counts['forced']/counts['misses'])
    print('All PD misses', sum(row[4]-row[7] for row in data.values()))
    print('Lower bound after omitting any BAliBase family',
          scores['all']['forced']-max(affected.values()))


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--root', type=Path)
    group.add_argument('--fetch', action='store_true')
    opts = parser.parse_args()
    saved = (DIR/'conflicts.tsv').read_text()
    if opts.fetch or opts.root:
        read = fetch() if opts.fetch else lambda name: (opts.root/PREFIX/name).read_bytes()
        assert saved == reproduce(read)
    describe(saved)


if __name__ == '__main__':
    main()
