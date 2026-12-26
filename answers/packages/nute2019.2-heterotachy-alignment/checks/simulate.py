"""Fixed-tree BAli-Phy experiment on artificial amino-acid strings."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from math import exp, expm1, log
import os
from pathlib import Path
import random
import subprocess as sp

AA = 'ARNDCQEGHILKMFPSTWYV'
TAXA = 'ABCD'
PENDANT = -0.95*log(0.55)
INNER = -0.95*log(0.82)
TREE = f'(A:{PENDANT:.16g},B:{PENDANT:.16g},(C:{PENDANT:.16g},D:{PENDANT:.16g}):{INNER:.16g});\n'
REGIMES = ('neutral', 'plus', 'minus', 'block', 'weak', 'strong', 'slow', 'switch')
REPLICATES = 96
ITERATIONS = 1000
BURN = 250
LENGTH = 56
CHAINS = 2
MASTER = 31415926


def rate(s):
    if s == 0:
        return 1., 1/19
    return s/expm1(s), -s/expm1(-s)/19


def profile(s):
    a, b = rate(s)
    h = b/(a+b)
    return h, h*a+(1-h)*(18/19+b)


def distribution(parent, fav, s, time, scaled=True):
    """Row of the transition matrix, or stationary probabilities at the root."""
    a, b = rate(s)
    h, mean = profile(s)
    t = time/mean if scaled else time
    r = 0 if parent is None else exp(-(a+b)*t)
    p = h+(int(parent == fav)-h)*r
    q = 0 if parent in (None, fav) else exp(-(1+b)*t)
    row = [p if c == fav else (1-p)/19+q*(int(c == parent)-1/19) for c in AA]
    assert min(row) >= -1e-14 and abs(sum(row)-1) < 1e-13
    return row


def sample(row, u):
    for c, w in zip(AA, row):
        if u < w:
            return c
        u -= w
    assert u < 1e-13
    return AA[-1]


def generate(rep, regime):
    """Common random numbers across regimes, including all indel events."""
    rng = random.Random(MASTER+rep)
    s = {'weak': 2., 'strong': 4., 'slow': 4., 'switch': 4.}.get(regime, 0.)
    scaled = regime != 'slow'
    cols = []
    for site in range(LENGTH):
        fav = rng.choice(AA)
        other = rng.choice(AA.replace(fav, ''))
        right = other if regime == 'switch' else fav
        signs = [rng.choice((-1, 1)) for _ in range(3)]
        if site % 8 == 0:
            block = signs[:]
        if regime == 'block':
            signs = block[:]
        signs.append((-1 if regime == 'minus' else 1)*signs[0]*signs[1]*signs[2])
        times = [-0.95*log(0.55+0.42*z) if regime in ('plus','minus','block')
                 else PENDANT for z in signs]
        a = sample(distribution(None, fav, s, 0, scaled), rng.random())
        b = sample(distribution(a, right, s, INNER, scaled), rng.random())
        row = [sample(distribution(a if i < 2 else b, fav if i < 2 else right,
                                   s, times[i], scaled), rng.random()) for i in range(4)]
        col = [c if rng.random() >= .07 else '-' for c in row]
        if any(c != '-' for c in col):
            cols.append(col)
        for i in range(4):
            letter = rng.choice(AA)
            if rng.random() < .04:
                cols.append([letter if i == j else '-' for j in range(4)])
    return {name: ''.join(col[i] for col in cols) for i,name in enumerate(TAXA)}


def fasta(rows):
    return ''.join('>'+k+'\n'+rows[k]+'\n' for k in TAXA)


def prepare(rep, regime, chain):
    truth = generate(rep, regime)
    raw = fasta({k:s.replace('-', '') for k,s in truth.items()})
    seed = MASTER+10000+(rep*len(REGIMES)+REGIMES.index(regime))*CHAINS+chain
    command = ['bali-phy', 'data.fasta', '-A', 'Amino-Acids', '-S', 'JC69',
               '-I', 'RS07', '-F', 'tree=tree', '--scale=1', '--seed', str(seed), '-U',
               '-i', str(ITERATIONS), '-n', 'run', '--indel-rates=constant']
    return {'tree':TREE, 'data.fasta':raw, 'truth.fasta':fasta(truth)}, command


def location(base, rep, regime, chain):
    return base/f'{rep:03d}'/regime/str(chain)


def run(task):
    base, rep, regime, chain = task
    d = location(base, rep, regime, chain).resolve()
    files, command = prepare(rep, regime, chain)
    if not d.exists():
        d.mkdir(parents=True)
        for name, content in files.items():
            with (d/name).open('x') as f:
                f.write(content)
        env = dict(os.environ, TMPDIR=str(d))
        with (d/'output.log').open('x') as log_file:
            sp.run(command, cwd=d, stdout=log_file, stderr=sp.STDOUT,
                   check=True, env=env, timeout=900)
    for name, content in files.items():
        assert (d/name).read_text() == content
    out = d/'run-1'
    meta = json.loads((out/'C1.run.json').read_text())
    assert meta['program']['version'] == '4.3' and meta['command'] == command
    assert meta['seed'] == int(command[command.index('--seed')+1])
    assert meta['smodels'][0]['main'] == 'JC69' and meta['imodels'][0]['main'] == 'RS07'
    trace = (out/'C1.P1.fastas').read_bytes()
    iters = [int(s.split()[-1]) for s in trace.splitlines() if s.startswith(b'iterations = ')]
    assert iters == list(range(0,ITERATIONS+1,10))
    assert int((out/'C1.log').read_text().splitlines()[-1].split()[0]) == ITERATIONS
    return rep, regime, chain, hashlib.sha256(trace).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int, default=REPLICATES)
    opt = parser.parse_args()
    assert 0 <= opt.start < opt.stop <= REPLICATES
    tasks = [(opt.output, rep, regime, chain) for rep in range(opt.start,opt.stop)
             for regime in REGIMES for chain in range(CHAINS)]
    with ThreadPoolExecutor(opt.jobs) as pool:
        for result in pool.map(run, tasks):
            print(*result, flush=True)


if __name__ == '__main__':
    main()
