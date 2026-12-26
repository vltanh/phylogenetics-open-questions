#!/usr/bin/env python3
"""Generate standalone files or check alignment without writing."""
from pathlib import Path
import argparse
import json
import re

root=Path(__file__).resolve().parents[1]
modules=['Defs','Trees','Budget','Shape','Graft','Bellman']
texts=[]
for name in modules:
    src=(root/'MdcKernel'/f'{name}.lean').read_text()
    src=re.sub(r'^import .*\n','',src,flags=re.M).strip()
    texts.append(src.replace('namespace MdcKernel','namespace MdcKernelChallenge').replace('end MdcKernel','end MdcKernelChallenge'))
solution='import Mathlib\n\n/-! Standalone solution; imports no project proof module. -/\n\n'+'\n\n'.join(texts)+'\n'
lines=solution.splitlines(keepends=True)
out=[];names=[];defs=[];stack=[];i=0
while i<len(lines):
    line=lines[i]
    ns=re.match(r'^namespace (\w+)',line)
    en=re.match(r'^end (\w+)',line)
    if ns:stack.append(ns.group(1))
    if en:
        assert stack and stack[-1]==en.group(1),(stack,en.group(1))
        stack.pop()
    dec=re.match(r'^(?:def|inductive) (\w+)',line)
    if dec:defs.append('.'.join(stack+[dec.group(1)]))
    th=re.match(r'^ theorem (\w+)',line)
    if not th:
        out.append(line);i+=1;continue
    names.append('.'.join(stack+[th.group(1)]))
    header=[line];i+=1
    while ':= by' not in header[-1]:
        header.append(lines[i]);i+=1
    out.extend(header)
    if header[-1].partition(':= by')[2].strip():
        if i < len(lines) and not lines[i].strip():out.append('\n')
    else:
        out.append('  sorry\n\n')
    while i<len(lines) and not re.match(r'^( theorem |end |namespace |def |inductive |/--|variable )',lines[i]):i+=1
challenge=''.join(out).replace('Standalone solution; imports no project proof module.','Standalone challenge; every theorem is an intentional independent obligation.')
assert re.findall(r'^(?:def|inductive) (\w+)', challenge, re.M) == [n.rsplit('.', 1)[-1] for n in defs]
config={'challenge_module':'MdcKernel.Challenge','solution_module':'MdcKernel.Solution',
        'theorem_names':names,'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
paths={'palomar/MdcKernel/Challenge.lean':challenge,'palomar/MdcKernel/Solution.lean':solution,
       'palomar/MdcKernel/comparator.json':json.dumps(config,indent=2)+'\n',
       'scripts/Audit.lean':'import MdcKernel.Main\n\n'+''.join('#print axioms '+n.replace('MdcKernelChallenge','MdcKernel',1)+'\n' for n in names)}
p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
for name,text in paths.items():
    path=root/name
    if a.check:assert path.read_text()==text,name+' is not synchronized'
    else:path.write_text(text)
print(f'{len(names)} theorem statements and {len(defs)} definitions synchronized; no Lean execution')
