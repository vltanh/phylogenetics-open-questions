#!/usr/bin/env python3
"""Run inside `lake env`: compile sequentially, check copies, then audit axioms.
Dependencies must already be present (e.g. `lake exe cache get`).
"""
from pathlib import Path
import os,subprocess,sys
ROOT=Path(__file__).resolve().parent.parent
os.chdir(ROOT)
modules=['Trees','Restriction','Probability','Coloring','Reduction','Input','Promises','Size','QueryIdentity','Main']
base=ROOT/'.lake/build/lib/lean/ExpectedSubtrees';base.mkdir(parents=True,exist_ok=True)
for name in modules:
    print(f'Checking ExpectedSubtrees.{name}',flush=True)
    subprocess.run(['lean','-j1','-DautoImplicit=false','-o',str(base/(name+'.olean')),f'ExpectedSubtrees/{name}.lean'],check=True)
mirror = base / 'ChallengeDefs'
mirror.mkdir(exist_ok=True)
for name in ['Trees', 'Restriction', 'Probability', 'Coloring', 'Reduction', 'Input', 'Promises']:
    subprocess.run(
        ['lean', '-j1', '-DautoImplicit=false', '-o', str(mirror / f'{name}.olean'),
         f'palomar/ExpectedSubtrees/ChallengeDefs/{name}.lean'], check=True
    )
for name in ['Challenge','Solution']:
    print(f'Checking independent {name}',flush=True)
    subprocess.run(['lean','-j1','-DautoImplicit=false','-o',str(base/(name+'.olean')),f'palomar/ExpectedSubtrees/{name}.lean'],check=True)
subprocess.run([sys.executable,'scripts/sync_challenge_defs.py','--check'],check=True)
subprocess.run(['lean','-j1','-DautoImplicit=false','scripts/Audit.lean'],check=True)
print('PASS: proof library, Challenge, Solution, copied definitions and axiom audit')
