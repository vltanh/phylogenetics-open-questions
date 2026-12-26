#!/usr/bin/env python3
"""Rebuild/check standalone Challenge, Solution, comparator, and axiom audit."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NS = 'BestSupport'
TARGET = 'BestSupportChallenge'
defs = (ROOT/NS/'Defs.lean').read_text()
main = (ROOT/NS/'Main.lean').read_text()
prefix = defs[:defs.rindex('end '+NS)].replace('namespace '+NS, 'namespace '+TARGET)
prefix = prefix.replace('open MeasureTheory Finset', 'open MeasureTheory Finset Filter')
body = main[main.index('namespace '+NS)+len('namespace '+NS):main.rindex('end '+NS)].strip()
matches = list(re.finditer(r'^theorem ([a-zA-Z0-9_]+)',body,re.M))
headers = []
names = []
for i, match in enumerate(matches):
    end = matches[i+1].start() if i+1<len(matches) else len(body)
    block = body[match.start():end]
    headers.append(block[:block.index(':= by')].rstrip()+' := by\n  sorry\n')
    names.append(match.group(1))
challenge = prefix+'\n\n'+'\n'.join(headers)+'\nend '+TARGET+'\n'
solution = prefix+'\n\n'+body+'\n\nend '+TARGET+'\n'
config = {'challenge_module':NS+'.Challenge','solution_module':NS+'.Solution',
          'theorem_names':[TARGET+'.'+n for n in names], 'definition_names':[],
          'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
audit = 'import BestSupport.Main\n\n'+'\n'.join('#print axioms '+NS+'.'+n for n in names)+'\n'
files = {ROOT/'palomar'/NS/'Challenge.lean':challenge,
         ROOT/'palomar'/NS/'Solution.lean':solution,
         ROOT/'palomar'/NS/'comparator.json':json.dumps(config,indent=2)+'\n',
         ROOT/'scripts'/'Audit.lean':audit}
check = argparse.ArgumentParser(); check.add_argument('--check',action='store_true'); args=check.parse_args()
for path, contents in files.items():
    if args.check:
        assert path.read_text()==contents, 'stale generated file: '+str(path)
    else:
        path.parent.mkdir(parents=True,exist_ok=True); path.write_text(contents)
print(('checked' if args.check else 'generated')+' '+str(len(names))+' matching theorem targets')
