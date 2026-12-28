#!/usr/bin/env python3
from pathlib import Path
import hashlib,importlib.util,json,re,sys
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('sync',ROOT/'lean/scripts/sync_interfaces.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
main=(ROOT/'lean/UPSGauge/Main.lean').read_text()
solution=(ROOT/'lean/palomar/UPSGauge/Solution.lean').read_text()
challenge=(ROOT/'lean/palomar/UPSGauge/Challenge.lean').read_text()
assert re.findall(r"^\s*(?:public\s+)?import\s+(\S+)",challenge,re.M)==["Mathlib"]
assert solution==main.replace('namespace UPSGauge','namespace UPSGaugeChallenge').replace('end UPSGauge','end UPSGaugeChallenge')
for text in (main,solution):assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b',m.without_comments(text))
c={n:(k,t) for k,n,t in m.declarations(challenge)}
s={n:(k,t) for k,n,t in m.declarations(solution)}
for name in m.TARGETS:
    assert c[name][0]==s[name][0]=='theorem'
    assert c[name][1].split(':=',1)[0]==s[name][1].split(':=',1)[0]
    assert ':= by\n  sorry' in c[name][1]
defs=[]
for n,(k,t) in c.items():
    if k!='theorem':assert s[n]==(k,t);defs.append(n)
config=json.loads((ROOT/'lean/palomar/UPSGauge/comparator.json').read_text())
assert config['theorem_names']==['UPSGaugeChallenge.'+n for n in m.TARGETS]
assert config['definition_names']==[]
fixed=json.loads((ROOT/'lean/palomar/UPSGauge/fixed_definitions.json').read_text())
assert fixed['definitions']==[
    {'name':'UPSGaugeChallenge.'+n,'declaration_sha256':hashlib.sha256(c[n][1].encode()).hexdigest()}
    for n in defs]
assert challenge.count('\n  sorry')==len(m.TARGETS)
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
for p in manifest['packages']:assert re.fullmatch('[0-9a-f]{40}',p['rev'])
result={'status':'passed','targets':len(m.TARGETS),'fixed_definitions':len(defs),
 'source_solution_admissions':0}
assert set(config['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert config['enable_nanoda']
if len(sys.argv)>1:
    import jsonschema,yaml
    schema=json.loads(Path(sys.argv[1]).read_text())
    metadata=yaml.safe_load((ROOT/'lean/palomar/UPSGauge/formalization.yaml').read_text())
    jsonschema.Draft202012Validator(schema).validate(metadata)
    assert [s['lean'] for s in metadata['alignment']['statements']]==config['theorem_names']
    assert all(s['module']=='UPSGauge.Solution' for s in metadata['alignment']['statements'])

print(json.dumps(result,indent=2))
(ROOT/'checks/package_verification.json').write_text(json.dumps(result,indent=2)+'\n')
