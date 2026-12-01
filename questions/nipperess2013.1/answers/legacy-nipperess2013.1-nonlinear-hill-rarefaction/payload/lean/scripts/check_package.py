"""Source-only checks. Does not elaborate or kernel-check Lean."""
from pathlib import Path
import re,json
r=Path(__file__).resolve().parents[1]; p=r/'palomar/HillRarefaction'
c=(p/'Challenge.lean').read_text();s=(p/'Solution.lean').read_text()
t=json.loads((r/'scripts/targets.json').read_text());cfg=json.loads((p/'comparator.json').read_text())
def signatures(text):
 out={}
 for hit in re.finditer(r'^theorem ([A-Za-z0-9_]+)\b',text,re.M):
  name=hit.group(1);assert name not in out
  out[name]=text[hit.start():text.index(' :=',hit.start())]
 return out
cs,ss=signatures(c),signatures(s)
assert cs==ss and list(cs)==list(t)
assert cfg['theorem_names']==['HillRarefactionChallenge.'+x for x in t]
for name,item in t.items():
 assert cs[name]==signatures((r/f'HillRarefaction/{item["module"]}.lean').read_text())[name]
for fname,tag in [('Defs.lean','SHARED DEFINITIONS'),('PackedDefs.lean','SHARED PACKED DEFINITIONS'),('ConditionedDefs.lean','SHARED CONDITIONED DEFINITIONS')]:
 original=(r/'HillRarefaction'/fname).read_text()
 def block(text):
  return text[text.index('-- BEGIN '+tag):text.index('-- END '+tag)+len('-- END '+tag)]
 assert block(c)==block(original)
assert not re.search(r'^\s*(?:public )?import (?:all )?HillRarefaction',c,re.M)
for f in list((r/'HillRarefaction').glob('*.lean'))+[p/'Solution.lean']:
 text=re.sub(r'/\-.*?\-/','',f.read_text(),flags=re.S);text=re.sub(r'--[^\n]*','',text)
 assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',text),f
assert len(re.findall(r'^\s*sorry\s*$',c,re.M))==len(cs)
x=json.loads((r/'lake-manifest.json').read_text());assert x['name']=='HillRarefaction'
assert next(q['rev'] for q in x['packages'] if q['name']=='mathlib')=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(f'{len(cs)} unique literal target signatures match; all three definition blocks match.')
print('No library/Solution proof holes or custom axioms; dependency pins match.')
print('Lean compilation, kernel validation, enforcing audit and Comparator NOT run.')
