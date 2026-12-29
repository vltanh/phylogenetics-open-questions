#!/usr/bin/env python3
"""Check exact statement alignment and absence of proof holes. Does NOT run Lean."""
import json,re
from pathlib import Path
root=Path(__file__).resolve().parents[1]
lean=root/'lean'
def signatures(text):
    out={}
    for m in re.finditer(r'^theorem\s+(\w+)(?:(?!^theorem\s)[\s\S])*?(?= :=)',text,re.M):
        assert m[1] not in out, ('duplicate',m[1])
        out[m[1]]=m[0]
    assert len(out)==len(re.findall(r'^theorem\s+',text,re.M)), 'Unparsed theorem header.'
    return out
exports=json.loads((root/'checks/exports.json').read_text())
names=[x[0] for x in exports]
defs=(lean/'NonlinearRarefaction/Defs.lean').read_text()
challenge=(lean/'palomar/NonlinearRarefaction/Challenge.lean').read_text()
solution=(lean/'palomar/NonlinearRarefaction/Solution.lean').read_text()
assert challenge.startswith(defs), 'Challenge definitions differ.'
assert re.findall(r'^import\s+(\S+)',challenge,re.M)==['Mathlib'], 'Challenge imports more than Mathlib.'
cs,ss=signatures(challenge),signatures(solution)
lib=signatures('\n'.join(x.read_text() for x in sorted((lean/'NonlinearRarefaction').glob('*.lean'))))
assert set(cs)==set(ss)==set(names)
for name in names:
    assert cs[name]==ss[name]==lib[name],name
config=json.loads((lean/'palomar/NonlinearRarefaction/comparator.json').read_text())
assert config['theorem_names']==['NonlinearRarefactionChallenge.'+n for n in names]
assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
for path in list((lean/'NonlinearRarefaction').glob('*.lean'))+[lean/'palomar/NonlinearRarefaction/Solution.lean']:
    text=path.read_text()
    text=re.sub(r'/\-[\s\S]*?\-/','',text)
    text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',text),path
assert len(re.findall(r'^  sorry$',challenge,re.M))==len(names)
assert 'throwError' in (lean/'scripts/Audit.lean').read_text()
manifest=json.loads((lean/'lake-manifest.json').read_text())
mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(f'{len(names)} literal library/Challenge/Solution signatures matched.')
print('Shared definitions, dependency pins, comparator and proof-hole scans passed.')
print('Lean elaboration, kernel checking, audit execution and Palomar execution are UNRUN.')
