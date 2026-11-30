#!/usr/bin/env python3
"""Check source fidelity and metadata. This is not Lean compilation."""
from pathlib import Path
import hashlib, json, re, subprocess, sys
import yaml, jsonschema
ROOT = Path(__file__).resolve().parents[1]
config_path = next((ROOT/'lean/palomar').glob('*/comparator.json'))
config = json.loads(config_path.read_text())
project = config['challenge_module'].split('.')[0]
challenge = (config_path.parent/'Challenge.lean').read_text()
solution = (config_path.parent/'Solution.lean').read_text()
defs = (ROOT/'lean'/project/'Defs.lean').read_text()
def clean(text):
    while '/-' in text:
        start = text.index('/-'); depth=1; pos=start+2
        while depth:
            if text[pos:pos+2]=='/-': depth+=1; pos+=2
            elif text[pos:pos+2]=='-/': depth-=1; pos+=2
            else: pos+=1
            assert pos <= len(text), 'unterminated block comment'
        text = text[:start]+' '+text[pos:]
    return re.sub(r'--[^\n]*', '', text)
def shared(text):
    if '-- BEGIN SHARED DEFINITIONS' in text:
        return text.split('-- BEGIN SHARED DEFINITIONS',1)[1].split('-- END SHARED DEFINITIONS',1)[0].strip()
    return text[text.index('namespace '+project):].strip()
assert shared(challenge)==shared(defs), 'definition drift'
subprocess.run([sys.executable, str(ROOT/'lean/scripts/check_alignment.py')],check=True,stdout=subprocess.DEVNULL)
assert re.findall(r'^import (.+)$', challenge,re.M)==['Mathlib'], 'Challenge imports project proofs'
def signature(text,name):
    m=re.search(r'\b(?:theorem|lemma)\s+'+re.escape(name)+r'\b', text)
    assert m, name
    end=text.index(':=',m.start())
    header=re.sub(r'^lemma\b','theorem',text[m.start():end])
    return re.sub(r'\s+',' ',header).strip()
source_files=sorted((ROOT/'lean'/project).glob('*.lean'))
source='\n'.join(p.read_text() for p in source_files)
for target in config['theorem_names']:
    name=target.rsplit('.',1)[1]
    assert signature(challenge,name)==signature(solution,name)==signature(source,name), 'statement drift: '+name
for path in source_files+[config_path.parent/'Solution.lean']:
    s=clean(path.read_text())
    assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe)\b',s), str(path)
    assert not re.search(r'^\s*(axiom|constant|opaque)\b',s,re.M), str(path)
assert len(re.findall(r'\bsorry\b',clean(challenge)))==len(config['theorem_names'])
schema_path=ROOT/'checks/formalization-v0.4.schema.json'
schema=json.loads(schema_path.read_text())
metadata=yaml.safe_load((config_path.parent/'formalization.yaml').read_text())
errors=list(jsonschema.Draft7Validator(schema).iter_errors(metadata))
assert not errors, '\n'.join(e.message for e in errors)
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF')
print(json.dumps({'result':'PASS','target_count':len(config['theorem_names']),
  'shared_definitions_identical':True,'target_signatures_identical':True,
  'independent_challenge':True,'implementation_proof_holes':0,'custom_axioms':0,
  'metadata_schema':'official v0.4','metadata_errors':0,
  'schema_sha256':hashlib.sha256(schema_path.read_bytes()).hexdigest(),
  'mathlib_commit':mathlib['rev'],'pdf_present':True,
  'lean_compilation_run':False,'kernel_audit_run':False,'comparator_run':False,
  'nanoda_run':False},indent=2))
