#!/usr/bin/env python3
"""Compare shared definitions, theorem headers, configuration and metadata."""
from pathlib import Path
import hashlib,json,re,sys
import package
ROOT=Path(__file__).resolve().parents[1]


def strip_comments(s):
    out=[];i=0;depth=0
    while i<len(s):
        if depth:
            if s.startswith('/-',i):depth+=1;i+=2
            elif s.startswith('-/',i):depth-=1;i+=2
            else:i+=1
        elif s.startswith('/-',i):depth=1;i+=2
        elif s.startswith('--',i):
            k=s.find('\n',i);i=len(s) if k<0 else k
        else:out.append(s[i]);i+=1
    assert depth==0,'unclosed Lean comment'
    return ''.join(out)

recs=package.headers();defs=(ROOT/'lean/JointSupport/Defs.lean').read_text()
challenge=(ROOT/'lean/palomar/JointSupport/Challenge.lean').read_text()
solution=(ROOT/'lean/palomar/JointSupport/Solution.lean').read_text()
body=challenge.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
assert body==defs,'shared definitions differ'
assert not re.search(r'^(?:public )?import JointSupport\.',challenge,re.M),'challenge imports implementation'
assert not re.search(r'^(?:public )?import .*Challenge',solution,re.M),'solution imports challenge'
for r in recs:
    for label,text in [('Challenge',challenge),('Solution',solution)]:
        h=re.search(r'^theorem '+r['name']+r'\b[\s\S]*? := by',text,re.M)
        assert h and h.group(0)[:-6]==r['header'],(label,r['name'])
for p in list((ROOT/'lean/JointSupport').glob('*.lean'))+[ROOT/'lean/palomar/JointSupport/Solution.lean']:
    assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(p.read_text())),p
holes=len(re.findall(r'\bsorry\b',strip_comments(challenge)))
assert holes==len(recs)
config=json.load(open(ROOT/'lean/palomar/JointSupport/comparator.json'))
assert config['theorem_names']==['JointSupportChallenge.'+r['name'] for r in recs]
assert len(set(config['theorem_names']))==len(recs)
assert config['definition_names']==[]
for p in (ROOT/'lean').rglob('*.lean'):
    assert strip_comments(p.read_text()).lstrip().startswith('module'),p
    assert len(p.read_text().splitlines())<=10000,p
assert len(challenge.splitlines())<=1000 and len(challenge.encode())<=100*1024
assert config['permitted_axioms']==['propext','Classical.choice','Quot.sound']
assert config['enable_nanoda'] is True
manifest=json.load(open(ROOT/'lean/lake-manifest.json'))
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
import yaml
metadata=yaml.safe_load((ROOT/'lean/palomar/JointSupport/formalization.yaml').read_text())
assert [x['lean'] for x in metadata['alignment']['statements']]==config['theorem_names']
assert metadata['status']['sorry_count']==0 and metadata['status']['sorry_in_definitions']==0
assert set(metadata['status']['axioms']) == set(config['permitted_axioms'])
assert [x['declaration'] for x in metadata['status']['main_results']] == config['theorem_names']
assert all(x['type'] in ['paper','book','web discussion','folklore','original-proof','other'] for x in metadata['sources'])
assert any(x['relationship'] in ['formalizes','adapts','independently-proves'] for x in metadata['sources'])
assert all(x['type'] != 'original-proof' for x in metadata['sources']), 'source-based metadata cannot also assert original mode'
result={'passed':True,'targets':len(recs),'literal_shared_definitions':len(re.findall(r'^def (\w+)',defs,re.M)),
 'intentional_challenge_placeholders':holes,'proof_admissions':0,'custom_axioms':0,
 'shared_definitions_sha256':hashlib.sha256(defs.encode()).hexdigest(),
 'verification':'Source and interface comparisons'}
(ROOT/'checks/source-audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
