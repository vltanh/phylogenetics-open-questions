#!/usr/bin/env python3
"""Check fixed definitions, exact target signatures, admissions, pins and metadata."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
import yaml,jsonschema
ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean';PAL=LEAN/'palomar/ReversalMedian'
def signatures(text):
    text = re.sub('/\\-.*?\\-/', '', text, flags=re.S)
    text = re.sub('--[^\\n]*', '', text)
    result = {}
    for match in re.finditer('\\btheorem\\s+(\\w+)\\b', text):
        depth, i = (0, match.end())
        while i < len(text):
            if text[i:i + 2] == ':=' and depth == 0:
                result[match.group(1)] = ' '.join(text[match.end():i].split())
                break
            if text[i] in '([{':
                depth += 1
            elif text[i] in ')]}':
                depth -= 1
            i += 1
        else:
            raise AssertionError('Missing theorem body: ' + match.group(1))
    return result
subprocess.run([sys.executable,str(LEAN/'scripts/sync_challenge_defs.py'),'--check'],check=True)
challenge=(PAL/'Challenge.lean').read_text();solution=(PAL/'Solution.lean').read_text()
c=signatures(challenge);s=signatures(solution)
library='\n'.join(p.read_text() for p in (LEAN/'ReversalMedian').glob('*.lean'))
l=signatures(library)
assert c==s and len(c)==8
assert all(l[n]==v for n,v in c.items())
cfg=json.loads((PAL/'comparator.json').read_text())
assert set(cfg['theorem_names'])=={'ReversalMedianChallenge.'+n for n in c}
assert cfg['permitted_axioms']==['propext','Quot.sound','Classical.choice'] and cfg['enable_nanoda'] is True
imports=re.findall(r'^public import (.+)$',challenge,re.M)
assert imports==['Mathlib.Data.Finset.Card','Mathlib.Data.Sym.Sym2','Mathlib.Tactic']
for p in [*(LEAN/'ReversalMedian').glob('*.lean'),PAL/'Challenge.lean',PAL/'Solution.lean']:
 text=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
 text=re.sub(r'--[^\n]*','',text)
 if p.name=='Challenge.lean':assert len(re.findall(r'\bsorry\b',text))==8
 else:assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|opaque)\b',text),p
fidelity=json.loads((ROOT/'checks/target-fidelity.json').read_text())
assert fidelity['original_public_theorem_headers_preserved']==26
for entry in fidelity['original_mathematical_source_files']:
 assert hashlib.sha256((ROOT/entry['file']).read_bytes()).hexdigest()==entry['sha256']
metadata=yaml.safe_load((PAL/'formalization.yaml').read_text())
schema=json.loads((ROOT/'checks/schema/formalization-v0.4.schema.json').read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert metadata['status']['axioms']==['propext','Quot.sound','Classical.choice']
assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
manifest=json.loads((LEAN/'lake-manifest.json').read_text());assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print('PASS: 8 exact targets, 26 original theorem headers, unchanged mathematical source, genuine definitions, admission scan, pinned dependencies and official v0.4 schema')
