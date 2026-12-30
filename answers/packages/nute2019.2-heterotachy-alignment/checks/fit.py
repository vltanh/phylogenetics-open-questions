"""Refit the strong treatment under the generating mixture of fitness profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp

from simulate import AA, CHAINS, ITERATIONS, REPLICATES, location, prepare


def fit(s):
    def comp(k):
        entries = ','.join(f'("{c}",{s if c==k else 0}.0)' for c in AA)
        return 'MutSel(JC69,ss=mapFromList(['+entries+']))'
    return 'mixture(['+','.join(map(comp,AA))+'],frequencies=['+','.join('0.05' for _ in AA)+'])'


def matched(task):
    root, rep, regime, chain = task
    assert regime == 'matched'
    d = location(root,rep,regime,chain).resolve()
    files,cmd = prepare(rep,'strong',chain)
    cmd[cmd.index('JC69')] = fit(4)
    if not d.exists():
        d.mkdir(parents=True)
        for name,content in files.items():
            with (d/name).open('x') as f:
                f.write(content)
        with (d/'output.log').open('x') as log_file:
            sp.run(cmd, cwd=d, stdout=log_file, stderr=sp.STDOUT, check=True,
                   env=dict(os.environ,TMPDIR=str(d)), timeout=1800)
    for name,content in files.items():
        assert (d/name).read_text() == content
    out = d/'run-1'
    meta = json.loads((out/'C1.run.json').read_text())
    assert meta['program']['version'] == '4.3' and meta['command'] == cmd
    assert meta['seed'] == int(cmd[cmd.index('--seed')+1])
    assert meta['smodels'][0]['main'].count('JC69 +> MutSel') == len(AA)
    assert meta['imodels'][0]['main'] == 'RS07'
    trace = (out/'C1.P1.fastas').read_bytes()
    assert [int(s.split()[-1]) for s in trace.splitlines() if s.startswith(b'iterations = ')] == list(range(0,ITERATIONS+1,10))
    assert int((out/'C1.log').read_text().splitlines()[-1].split()[0]) == ITERATIONS
    return rep,regime,chain,hashlib.sha256(trace).hexdigest()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int,default=REPLICATES)
    opt = parser.parse_args()
    assert 0 <= opt.start < opt.stop <= REPLICATES
    tasks = [(opt.output,rep,'matched',chain)
             for rep in range(opt.start,opt.stop) for chain in range(CHAINS)]
    with ThreadPoolExecutor(opt.jobs) as pool:
        for result in pool.map(matched,tasks):
            print(*result,flush=True)
