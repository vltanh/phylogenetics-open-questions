"""BAli-Phy 4.3 branch-mixture fits for the independent parity treatments."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from itertools import product
import math
import simulate as sim


def tagged_tree():
    txt = sim.TREE
    for n,c in enumerate(sim.TAXA,1):
        txt = txt.replace(c+':', c+':[&foreground='+str(n)+']')
    return txt


def source(template, regime):
    assert regime in ('plus','minus')
    parts = []
    for z in product((-1,1),repeat=3):
        signs = list(z)+[(1 if regime=='plus' else -1)*math.prod(z)]
        rates = [1.]+[-0.95*math.log(.55+.42*i)/sim.PENDANT for i in signs]
        pairs = ','.join(f'("class{i}-",scaleTo {r:.17f} q)' for i,r in enumerate(rates))
        parts.append('(makeBranchModel classes ['+pairs+'],0.125)')
    model = ('sample_smodel alpha t = Discrete ['+',\n    '.join(parts)+']\n'
             '  where\n    q = jukes_cantor alpha\n    classes = foregroundBranches t "foreground"')
    definition = 'sample_smodel alpha  = jukes_cantor alpha'
    call = 'sample_smodel aa'
    assert template.count(definition) == template.count(call) == 1
    return template.replace(definition,model).replace(call,call+' tree')


def branch_run(task):
    import hashlib
    import json
    import os
    import subprocess as sp
    base, rep, name, chain = task
    assert name in ('fitplus','fitminus')
    regime = name[3:]
    original = sim.location(base,rep,regime,chain)
    d = sim.location(base,rep,name,chain).resolve()
    files, cmd = sim.prepare(rep,regime,chain)
    template = (original/'run-1/BAliPhy.Main.hs').read_text()
    files['tree'] = tagged_tree()
    files['Main.hs'] = source(template,regime)
    command = ['bali-phy','--seed',cmd[cmd.index('--seed')+1],'run','Main.hs']
    if not d.exists():
        d.mkdir(parents=True)
        for file, content in files.items():
            with (d/file).open('x') as f:
                f.write(content)
        with (d/'output.log').open('x') as log:
            sp.run(command,cwd=d,stdout=log,stderr=sp.STDOUT,check=True,
                   env=dict(os.environ,TMPDIR=str(d)), timeout=1800)
        (d/'command.json').write_text(json.dumps(command))
    for file, content in files.items():
        assert (d/file).read_text() == content
    assert json.loads((d/'command.json').read_text()) == command
    out = d/'run-1'
    trace = (out/'C1.P1.fastas').read_bytes()
    assert [int(s.split()[-1]) for s in trace.splitlines() if s.startswith(b'iterations = ')] == list(range(0,sim.ITERATIONS+1,10))
    assert int((out/'C1.log').read_text().splitlines()[-1].split()[0]) == sim.ITERATIONS
    return rep,name,chain,hashlib.sha256(trace).hexdigest()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int,default=sim.REPLICATES)
    opt = parser.parse_args()
    assert 0 <= opt.start < opt.stop <= sim.REPLICATES
    tasks = [(opt.output,rep,regime,chain) for rep in range(opt.start,opt.stop)
             for regime in ('fitplus','fitminus') for chain in range(sim.CHAINS)]
    with ThreadPoolExecutor(opt.jobs) as pool:
        for result in pool.map(branch_run,tasks):
            print(*result,flush=True)
