#!/usr/bin/env python3
"""Source-only consistency audit. This is not a Lean parser or kernel check."""
from pathlib import Path
import importlib.util,json,re,sys
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('sync',ROOT/'lean/scripts/sync_palomar.py')
sync=importlib.util.module_from_spec(spec);spec.loader.exec_module(sync)

def strip_comments(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s[i:i+2]=='/-':depth+=1;i+=2
        elif depth and s[i:i+2]=='-/':depth-=1;i+=2
        elif depth:i+=1
        elif s[i:i+2]=='--':
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    assert depth==0,'unclosed block comment'
    return ''.join(out)

for name,expected in sync.expected().items():
    assert (ROOT/'lean/palomar/PatternFPTAS'/name).read_text()==expected,name
proofs=sorted((ROOT/'lean/PatternFPTAS').glob('*.lean'))+[ROOT/'lean/palomar/PatternFPTAS/Solution.lean']
for p in proofs:
    clean=strip_comments(p.read_text())
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',clean),p
for name in ('Challenge','Solution'):
    s=(ROOT/f'lean/palomar/PatternFPTAS/{name}.lean').read_text()
    assert re.findall(r'^import (.*)$',s,re.M)==['Mathlib']
challenge=strip_comments((ROOT/'lean/palomar/PatternFPTAS/Challenge.lean').read_text())
assert len(re.findall(r'\bsorry\b',challenge))==len(sync.targets())==15
report={'status':'passed','source_only':True,'proof_files_checked':len(proofs),'targets':15,'intentional_challenge_holes':15,'proof_library_or_solution_admissions':0,'custom_axiom_declarations':0,'shared_definitions_and_target_headers_identical':True,'solution_body_matches_library':True,'lean_compiled':False,'kernel_checked':False,'comparator_run':False,'nanoda_run':False}
(ROOT/'checks/source-audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
