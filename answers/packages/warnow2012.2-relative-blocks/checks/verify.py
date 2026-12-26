"""Finite model identities, implementation tests and experiment records."""

import argparse
from fractions import Fraction as F
from itertools import permutations, product
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import benchmark

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from purine import encode


def branch(x, d, i, f):
    yield (), d
    for s, q in [(x, 1-f), (-x, f)]:
        yield (s,), q * (1-d-i)
        for t in [-1, 1]:
            yield (s, t), q * i / 2


def moments():
    left = F(1, 8), F(1, 4), F(1, 10)
    right = F(1, 4), F(1, 16), F(1, 8)
    for args in [left, right]:
        d, i, f = args
        for sign in [-1, 1]:
            outcomes = list(branch(sign, *args))
            assert sum(q for _, q in outcomes) == 1
            assert sum(len(w)*q for w, q in outcomes) == 1-d+i
            assert sum(sum(w)*q for w, q in outcomes) == sign*(1-d)*(1-2*f)
        records = [(w, q/2) for s in [-1, 1] for w, q in branch(s, *args)]
        assert sum(sum(w)**2*q for w, q in records) == 1-d+i
        assert sum((sum(w)**4-3*len(w)**2+2*len(w))*q for w, q in records) == 0
    cross = sum(F(1, 2)*p*q*sum(u)*sum(v) for s in [-1, 1]
                for u, p in branch(s, *left) for v, q in branch(s, *right))
    assert cross == (1-left[0])*(1-2*left[2])*(1-right[0])*(1-2*right[2])
    for k in range(1, 6):
        for counts in product(range(3), repeat=k):
            P = [sum(counts[:j]) for j in range(k+1)]
            R = max(abs(p-j) for j, p in enumerate(P))
            for b in [1, 2, 4, 8]:
                assert all(abs(j*P[k]//b - P[j*k//b]) <= 2*R+2 for j in range(b+1))
    for n in range(1, 7):
        for a, b in product(range(n+1), repeat=2):
            s = sum((sum(y[:a])-sum(y[:b]))**2 for y in product([-1, 1], repeat=n))
            assert s == 2**n * abs(a-b)


def run_cli(folder):
    def infer(data, ok=True):
        out = subprocess.run([folder/'relative'], input=data, text=True, capture_output=True)
        assert (out.returncode == 0) == ok, (data[:80], out)
        return out.stdout, out.stderr

    words = ['1'*1024, '1'*63, '0'*257, '0'*64]
    for order in permutations(range(4)):
        data = ''.join(f'>t{i}\r\n{words[i][:19]}\r\n{words[i][19:]}\r\n' for i in order)
        text, meta = infer(data)
        assert benchmark.splits(text, range(4)) == {frozenset([0, 1])}
        assert 'bins 4 ' in meta
    for s in ['', '0101', '11']:
        tree, _ = infer(f'>t0\n{s}\n>t1\n10\n>t2\n01\n>t3\n11\n')
        benchmark.splits(tree, range(4))
    for data in ['>t0\n01\n>t1\n11', 'x\n>t0\n010\n', '>a\n1\n>b\n1\n>a\n0\n',
                 '>a\n0\n>b\n1\n>c\nN\n', '>t 0\n0\n>a\n1\n>b\n0\n']:
        infer(data, False)
    assert list(encode(['>G\n', 'aGcT\n'])) == ['>G\n', '1100\n']
    try:
        list(encode(['AC-G\n']))
    except ValueError:
        pass
    else:
        raise AssertionError('gap accepted')
    r = benchmark.run(folder, 4, 10000, 1009, 64, 64, 2048)
    assert r['target'] == 13 and min(r[k] for k in ('losses', 'changes', 'gains')) > 0
    assert r == {**benchmark.run(folder, 4, 10000, 1009, 64, 64, 2048),
                 'seconds': r['seconds']}


def records(folder, full):
    results = json.loads((ROOT/'checks/results.json').read_text())
    assert results
    paper = (ROOT/'docs/paper.tex').read_text()
    for r in results:
        n, k = r['taxa'], r['length']
        assert r['target'] == n-3 and n == 2**r['height']
        assert 0 <= r['recovered'] <= n-3
        assert 0 <= r['clipped'] <= n*(n-1)//2
        assert min(r[key] for key in ('losses', 'changes', 'gains')) > 0
        rates = f"({r['deletion']},{r['insertion']},{r['flip']})"
        row = (f"{n} & {k//1000} & {r['seed']} & $"+rates+"$ & "
               f"{r['bins']} & {r['clipped']} & "+'$'+f"{r['recovered']}/{n-3}"+'$'
               + f" & {r['seconds']:.2f}")
        assert row in paper, row
        if full:
            keys = ('height', 'length', 'seed', 'deletion', 'insertion', 'flip')
            observed = benchmark.run(folder, *(r[key] for key in keys))
            assert observed == {**r, 'seconds': observed['seconds']}, observed


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    args = argparse.ArgumentParser()
    args.add_argument('--full', action='store_true', help='Regenerate every simulated data set')
    opts = args.parse_args()
    moments()
    scratch = Path.home()/'.local/state/agent-scratch/relative-blocks'
    scratch.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        folder = Path(tmp)
        for src in [ROOT/'src/relative.cpp', ROOT/'checks/simulate.cpp']:
            subprocess.run([os.getenv('CXX', 'g++'), '-std=c++20', '-O3', '-Wall', '-Wextra',
                            '-pedantic', src, '-o', folder/src.stem], check=True,
                           env={**os.environ, 'TMPDIR': tmp})
        run_cli(folder)
        records(folder, opts.full)
    print('Model, endpoints, executable, split comparisons and experiment records passed.')


if __name__ == '__main__':
    main()
