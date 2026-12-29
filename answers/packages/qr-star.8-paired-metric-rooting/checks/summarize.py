"""Summarize normalized clade error and an exact paired test of root success."""
import csv
from fractions import Fraction
from math import comb
from pathlib import Path


def summarize(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 6*200
    for length in (.5, 2., 5.):
        for sites in (500, 5000):
            group = [r for r in rows if float(r['length']) == length and int(r['sites']) == sites]
            assert sorted(int(r['replicate']) for r in group) == list(range(200))
            data = [[int(r[k]) for r in group] for k in ('qrstar','disjoint','pooled')]
            assert all(0 <= x <= 6 for block in data for x in block)
            ok = [a.count(0)/len(a) for a in data]
            ncd = [sum(a)/(6*len(a)) for a in data]
            wins = sum(x > 0 == y for x, y in zip(data[0], data[2]))
            losses = sum(y > 0 == x for x, y in zip(data[0], data[2]))
            n = wins + losses
            p = min(1, 2*Fraction(sum(comb(n,k) for k in range(min(wins, losses)+1)), 2**n))
            print(length, sites, *(f'{v:.3f}' for v in ok + ncd), wins, losses, f'{float(p):.3g}')


def external(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 100
    for model in sorted({r['model'] for r in rows}):
        group = [r for r in rows if r['model'] == model]
        assert sorted(int(r['replicate']) for r in group) == list(range(1, 51))
        for name in ('qrstar', 'pooled'):
            errs = [int(r[name]) for r in group]
            assert all(0 <= e <= 199 for e in errs)
            print(model, name, errs.count(0)/len(errs), sum(errs)/(len(errs)*199))


if __name__ == '__main__':
    summarize(Path(__file__).with_name('paired.csv'))
    external(Path(__file__).with_name('s201.csv'))
