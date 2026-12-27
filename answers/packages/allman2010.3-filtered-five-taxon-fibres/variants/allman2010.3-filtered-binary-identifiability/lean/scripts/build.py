#!/usr/bin/env python3
"""Compile the project's Lean files directly, using Lake's installed dependencies."""
from pathlib import Path
import os,subprocess,sys
root=Path(__file__).resolve().parent.parent
pkgs=root/'.lake/packages'
out=root/'.lake/build/lib/lean'
env=os.environ.copy()
env['LEAN_PATH']=':'.join([str(out)]+[str(p/'.lake/build/lib/lean') for p in pkgs.iterdir() if p.is_dir()])
modules=sys.argv[1:] or ['Defs','Model','Fiber','Domain','GenericSymmetry','GenericReflection','SingleDefs','SingleModel','SingleFiber','SingleInterval','SingleMain','SingleReflection','SingleDomain','Main','ChallengeDefs','ChallengeSingleDefs','Challenge','Solution']
for name in modules:
 source=root/('palomar/FilteredBinary' if name in ['ChallengeDefs','ChallengeSingleDefs','Challenge','Solution'] else 'FilteredBinary')/(name+'.lean')
 dest=out/'FilteredBinary'/(name+'.olean'); dest.parent.mkdir(parents=True,exist_ok=True)
 print('Checking',name,flush=True)
 run=subprocess.run(['lean','-j','1','-DautoImplicit=false','-o',str(dest),str(source)],cwd=root,env=env)
 if run.returncode: raise SystemExit(run.returncode)
