"""Encode leaf alignments and replay the decoding and scoring checks."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
import csv
import hashlib
import io
from itertools import combinations
from statistics import fmean
import branch
import fit
import likelihood
from pathlib import Path
import subprocess as sp
import zipfile

import simulate as sim

REFITS = {'matched':'strong', 'fitplus':'plus', 'fitminus':'minus'}
ALL = (*sim.REGIMES,*REFITS)
HERE = Path(__file__).resolve().parent
N = (sim.ITERATIONS-sim.BURN)//10
SPLIT = N//2
NAMES = ('pool', 'pair', 'chain0', 'chain1', 'early', 'late')


def encode(rows, raw):
    assert set(rows) >= set(sim.TAXA)
    cols = []
    for k in sim.TAXA:
        assert rows[k].replace('-', '') == raw[k]
    for col in zip(*(rows[k] for k in sim.TAXA), strict=True):
        mask = sum(1 << i for i,c in enumerate(col) if c != '-')
        if mask:
            cols.append(mask)
    return bytes(cols)


def parse(block, raw):
    rows = {}
    for line in block.strip().splitlines():
        if line.startswith('>'):
            name = line[1:].strip()
            assert name not in rows
            rows[name] = ''
        elif line.strip():
            rows[name] += line.strip()
    return encode(rows, raw)


def materialize(masks, raw):
    streams = [iter(raw[k]) for k in sim.TAXA]
    rows = {k:'' for k in sim.TAXA}
    for m in masks:
        assert 1 <= m <= 15
        for i,k in enumerate(sim.TAXA):
            rows[k] += next(streams[i]) if m & (1 << i) else '-'
    assert all(not list(stream) for stream in streams)
    return sim.fasta(rows)


def experiment(rep, regime):
    truth = sim.generate(rep, REFITS.get(regime,regime))
    raw = {k:r.replace('-', '') for k,r in truth.items()}
    return encode(truth, raw), raw


def views(draws):
    a, b = draws[:N], draws[N:]
    assert len(a) == len(b) == N
    yield draws
    yield draws
    yield a
    yield b
    yield a[:SPLIT]+b[:SPLIT]
    yield a[-SPLIT:]+b[-SPLIT:]


def pack(task):
    root, rep, regime = task
    truth, raw = experiment(rep, regime)
    traces, draws, logs = [], [], []
    runner = sim.run if regime in sim.REGIMES else fit.matched if regime == 'matched' else branch.branch_run
    for chain in range(sim.CHAINS):
        traces.append(runner((root, rep, regime, chain))[-1])
        path = sim.location(root, rep, regime, chain)/'run-1/C1.P1.fastas'
        logs.append(str(likelihood.observed(path.parents[1])).encode())
        for block in path.read_text().split('iterations = ')[1:]:
            it, data = block.split('\n', 1)
            if int(it) > sim.BURN:
                draws.append(parse(data, raw))
    answers = []
    for method, subset in zip(NAMES, views(draws), strict=True):
        data = '\n'.join(materialize(s, raw) for s in subset)
        cmd = ['alignment-max', '--alphabet', 'Amino-Acids', '--sort', '0',
               '--score', 'wsum2' if method == 'pair' else 'wsum',
               '--column-pr', 'homology']
        result = sp.run(cmd, input=data, text=True, capture_output=True, check=True, timeout=60)
        answers.append(parse(result.stdout, raw))
    return b'\0'.join([s.encode() for s in traces]+logs+[truth]+draws+answers)


def positions(masks):
    used = [0]*4
    for m in masks:
        assert 1 <= m < 16
        before = tuple(used)
        col = []
        for i in range(4):
            if (1 << i) & m:
                col.append((i, used[i]))
                used[i] += 1
        yield before, tuple(used), tuple(col)


def pairs(masks):
    return {pair for _, _, col in positions(masks) for pair in combinations(col, 2)}


def optimum(inputs, output, pair, end):
    # Integer counts avoid any rounding dependence in the optimum.
    counts = Counter()
    edges = defaultdict(set)
    for trace in inputs:
        counts.update(c for _, _, c in trace)
        for x,y,c in trace:
            edges[x].add((y,c))
        assert trace[-1][1] == end

    def value(c):
        w = len(c)
        return (w*(w-1)//2 if pair else w)*counts[c]

    best = {end:0}
    for x in sorted(edges, reverse=True):
        best[x] = max(value(c)+best[y] for y,c in edges[x])
    actual = 0
    for x,y,c in positions(output):
        assert (y,c) in edges[x]
        actual += value(c)
    assert y == end
    assert actual == best[(0,)*4], (actual,best[(0,)*4])
    return actual


def audit(task):
    rep, regime, data = task
    trace0,trace1,log0,log1,truth,*masks = data.split(b'\0')
    assert all(len(bytes.fromhex(t.decode())) == 32 for t in (trace0,trace1))
    target, raw = experiment(rep, regime)
    assert target == truth
    theory = likelihood.initial(sim.fasta(raw), regime if regime in REFITS else 'neutral')
    assert max(abs(theory-float(v)) for v in (log0,log1)) < 1e-8, (regime,rep,theory,log0,log1)
    end = tuple(len(raw[k]) for k in sim.TAXA)
    ref = pairs(target)
    assert ref
    draws = [list(positions(m)) for m in masks[:-len(NAMES)]]
    results = masks[-len(NAMES):]
    identical = sum(raw[sim.TAXA[i]][j] == raw[sim.TAXA[k]][l] for (i,j),(k,l) in ref)
    errors = []
    for trace in draws:
        links = {pair for _,_,col in trace for pair in combinations(col,2)}
        hits = len(ref & links)
        errors.append(1-(hits/len(ref)+(hits/len(links) if links else 0))/2)
    row = [rep,regime,len(target),len(ref),identical, format(fmean(errors),'.12f')]
    for method, inputs, output in zip(NAMES, views(draws), results, strict=True):
        score = optimum(inputs, output, method == 'pair', end)
        predicted = pairs(output)
        row.extend([len(output),len(predicted),len(predicted & ref),score])
    return row


def header():
    return (['rep','regime','truth_len','truth_pairs','identical','draw_error'] +
            [m+'_'+f for m in NAMES for f in ('len','pairs','hits','score')])


def key(r, m):
    return f'{r:03d}/{m}'


def compress(target, jobs, source, tasks):
    with zipfile.ZipFile(target, 'x') as z, ProcessPoolExecutor(jobs, mp_context=get_context("spawn")) as workers:
        inputs = ((source,r,m) for r,m in tasks)
        for (r,m), data in zip(tasks, workers.map(pack,inputs), strict=True):
            item = zipfile.ZipInfo(key(r,m),(2026,12,15,0,0,0))
            item.external_attr = 0o100644 << 16
            z.writestr(item,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source', type=Path, help='regenerate from the output of simulate.py')
    parser.add_argument('--out', type=Path, default=HERE)
    parser.add_argument('--jobs', type=int, default=1)
    opt = parser.parse_args()
    tasks = [(r,m) for r in range(sim.REPLICATES) for m in ALL]
    target, scores = opt.out/'draws.zip', opt.out/'scores.tsv'
    if opt.source:
        opt.out.mkdir(parents=True,exist_ok=True)
        compress(target,opt.jobs,opt.source,tasks)
    with zipfile.ZipFile(target) as z, ProcessPoolExecutor(opt.jobs, mp_context=get_context("spawn")) as pool:
        assert z.namelist() == [key(r,m) for r,m in tasks]
        rows = pool.map(audit, ((r,m,z.read(key(r,m))) for r,m in tasks))
        text = io.StringIO()
        tab = csv.writer(text, delimiter='\t', lineterminator='\n')
        tab.writerow(header())
        tab.writerows(rows)
    if opt.source:
        with scores.open('x') as table:
            table.write(text.getvalue())
    assert text.getvalue() == scores.read_text()
    print(hashlib.sha256(target.read_bytes()).hexdigest(),target.name)


if __name__ == '__main__':
    main()
