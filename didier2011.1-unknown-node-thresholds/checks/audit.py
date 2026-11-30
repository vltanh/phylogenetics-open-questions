#!/usr/bin/env python3
"""Static interface/provenance checks; this does not run Lean or certify proofs."""
from pathlib import Path
import hashlib,json,re

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'
P=LEAN/'palomar/UnknownThresholds'

def headers(s):
    return {m.group(1):m.group(0) for m in re.finditer(r'^theorem (\w+)\b[\s\S]*? := by',s,re.M)}

def main():
    challenge=(P/'Challenge.lean').read_text(); solution=(P/'Solution.lean').read_text()
    defs=(LEAN/'UnknownThresholds/Defs.lean').read_text()
    expected='namespace UnknownThresholds'+defs.split('namespace UnknownThresholds',1)[1]
    copied=challenge.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
    assert copied==expected,'Challenge definitions drifted'
    ch,so=headers(challenge),headers(solution)
    assert ch==so,'Challenge/Solution theorem headers differ'
    comp=json.loads((P/'comparator.json').read_text())
    assert set(comp['theorem_names'])=={'UnknownThresholdsChallenge.'+n for n in ch}
    assert 'import Mathlib' in challenge and 'import UnknownThresholds' not in challenge
    assert 'import UnknownThresholds.Main' in solution
    assert not re.search(r'^import .*Challenge',solution,re.M)
    assert len(re.findall(r'^\s+sorry\s*$',challenge,re.M))==len(ch)==15
    # Strip Lean comments before looking for declarations/admissions.
    files=[]
    for path in LEAN.rglob('*.lean'):
        if path.name=='Challenge.lean' or '.lake' in path.parts: continue
        text=path.read_text()
        text=re.sub(r'/\-[\s\S]*?\-/','',text)
        text=re.sub(r'--[^\n]*','',text)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',text),str(path)
        files.append(str(path.relative_to(ROOT)))
    assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((LEAN/'lake-manifest.json').read_text())
    mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    schema_path=ROOT/'checks/formalization-v0.4.schema.json'
    provenance=json.loads((ROOT/'checks/schema-source.json').read_text())
    assert hashlib.sha256(schema_path.read_bytes()).hexdigest()==provenance['sha256']
    schema_status='not run: install PyYAML and jsonschema'
    try:
        import yaml,jsonschema
    except ImportError:
        pass
    else:
        metadata=yaml.safe_load((P/'formalization.yaml').read_text())
        jsonschema.validate(metadata,json.loads(schema_path.read_text()))
        assert metadata['status']['sorry_count']==0
        assert {x['lean'] for x in metadata['alignment']['statements']}==set(comp['theorem_names'])
        schema_status='passed (official pinned v0.4 schema)'
    result={'static_interface':'passed','targets':len(ch),'proof_source_files':len(files),
      'proof_admissions':0,'custom_axiom_declarations':0,'challenge_placeholders':len(ch),
      'definition_copy':'exact','theorem_headers':'exact','schema':schema_status,
      'lean_compilation':'not performed','kernel_verification':'not performed',
      'comparator':'not performed','nanoda':'not performed'}
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__': main()
