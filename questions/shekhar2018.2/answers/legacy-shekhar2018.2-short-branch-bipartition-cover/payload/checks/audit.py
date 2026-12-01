#!/usr/bin/env python3
"""Static source/interface audit only; it does not run or replace Lean."""
from pathlib import Path
import re,json
root=Path(__file__).resolve().parents[1]
lean=root/'lean';p=lean/'palomar/BipartitionCover'
def strip(s):
    s=re.sub(r'/\-[\s\S]*?\-/','',s)
    return re.sub(r'--[^\n]*','',s)
def actual_headers(s):
    d={}
    for m in re.finditer(r'(?m)^theorem\s+(\w+)[\s\S]*?\s*:=\s*by',s):
        d[m.group(1)]=' '.join(m.group(0).rsplit(':=',1)[0].split())
    return d
ch=(p/'Challenge.lean').read_text();sol=(p/'Solution.lean').read_text()
assert actual_headers(ch)==actual_headers(sol)
d=(lean/'BipartitionCover/Defs.lean').read_text()
def block(s):return s[s.index('-- BEGIN SHARED DEFINITIONS'):s.index('-- END SHARED DEFINITIONS')]
assert block(d)==block(ch)
assert re.findall(r'(?m)^public import (.+)$',ch)==['Mathlib']
assert len(ch.encode())<=100*1024 and len(ch.splitlines())<=1000
sources=list((lean/'BipartitionCover').glob('*.lean'))+[p/'Solution.lean']
for f in sources:
    s=f.read_text()
    assert s.startswith('module\n'),f
    assert len(s.splitlines())<=10000,f
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b',strip(s)),f
library_headers={}
for f in (lean/'BipartitionCover').glob('*.lean'):
    library_headers.update(actual_headers(f.read_text()))
for name,header in actual_headers(ch).items():
    candidate=library_headers[name]
    if '{Ω I : Type*}' in header and '{Ω I : Type*}' not in candidate:
        candidate=candidate.replace('theorem '+name,'theorem '+name+' {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]',1)
    assert candidate==header,('library target mismatch',name)
config=json.loads((p/'comparator.json').read_text())
assert set(n.split('.')[-1]for n in config['theorem_names'])==set(actual_headers(ch))
assert len(re.findall(r'\bsorry\b',strip(ch)))==len(config['theorem_names'])
assert all((lean/x).exists() for x in ['lean-toolchain','lake-manifest.json','lakefile.toml'])
print(json.dumps({'status':'passed','targets':len(config['theorem_names']),
 'proof_source_files':len(sources),'challenge_lines':len(ch.splitlines()),
 'challenge_bytes':len(ch.encode()),'kernel_checked':False},indent=2))
