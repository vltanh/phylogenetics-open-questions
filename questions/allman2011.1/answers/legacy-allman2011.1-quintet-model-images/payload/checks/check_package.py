#!/usr/bin/env python3
"""Static theorem fidelity, admission scan and metadata checks; never compiles Lean."""
from pathlib import Path
import json,re
import yaml,jsonschema
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'lean/QuintetImages'
PAL=ROOT/'lean/palomar/QuintetImages'

def headers(s):
    return {m.group(1):re.sub(r'\s+',' ',m.group(0)).strip()
        for m in re.finditer(r'^theorem\s+(\w+)\b.*?(?= := by)',s,re.M|re.S)}

def main():
    library='\n'.join(p.read_text() for p in sorted(LIB.glob('*.lean')))
    challenge=(PAL/'Challenge.lean').read_text();solution=(PAL/'Solution.lean').read_text()
    a,b,c=headers(library),headers(challenge),headers(solution)
    cfg=json.loads((PAL/'comparator.json').read_text());names=[n.split('.')[-1] for n in cfg['theorem_names']]
    assert set(a)==set(b)==set(c)==set(names)
    assert all(a[n]==b[n]==c[n] for n in names)
    assert challenge.splitlines()[0]=='import QuintetImages.Defs'
    assert 'import QuintetImages.Challenge' not in solution
    assert solution.splitlines()[0]=='import QuintetImages.Witnesses'
    assert len(re.findall(r'\bsorry\b',challenge))==len(names)==33
    for p in [*LIB.glob('*.lean'),PAL/'Solution.lean']:
        source=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
        source=re.sub(r'--[^\n]*','',source)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source),str(p)
    assert (LIB/'Defs.lean').read_text().splitlines()[0]=='import Mathlib'
    assert not re.search(r'^(theorem|lemma|axiom)\s', (LIB/'Defs.lean').read_text(),re.M)
    metadata=yaml.safe_load((PAL/'formalization.yaml').read_text())
    jsonschema.validate(metadata,json.loads((ROOT/'checks/formalization.schema.json').read_text()))
    assert {x['lean'] for x in metadata['alignment']['statements']}==set(cfg['theorem_names'])
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name']=='QuintetImages'
    assert any(p['name']=='mathlib' and p['inputRev']=='v4.37.0-rc1' and p['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8' for p in manifest['packages'])
    assert (ROOT/'docs/paper.pdf').exists()
    result={'synchronized_targets':len(names),'implementation_admissions':0,
       'intentional_challenge_holes':len(names),'schema':'v0.4 valid',
       'lean_compiled':False,'comparator_run':False}
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
