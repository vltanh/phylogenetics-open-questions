#!/usr/bin/env python3
"""Source-interface and metadata audit. This deliberately does not run Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]


def without_comments(text):
    result=[]
    i=depth=0
    while i<len(text):
        if text.startswith('/-',i):
            depth+=1; i+=2
        elif depth and text.startswith('-/',i):
            depth-=1; i+=2
        elif depth:
            if text[i]=='\n': result.append('\n')
            i+=1
        elif text.startswith('--',i):
            end=text.find('\n',i)
            i=len(text) if end<0 else end
        else:
            result.append(text[i]); i+=1
    assert depth==0, 'unclosed Lean comment'
    return ''.join(result)


def main():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_palomar.py'),'--check'],check=True)
    files=sorted((ROOT/'lean/FalseBridge').glob('*.lean'))
    files.append(ROOT/'lean/palomar/FalseBridge/Solution.lean')
    forbidden=re.compile(r'\b(?:sorry|admit|axiom|native_decide|sorryAx)\b|^\s*(?:unsafe|opaque|constant)\b',re.M)
    declarations=0
    for path in files:
        content=without_comments(path.read_text())
        assert not forbidden.search(content), f'proof escape in {path}'
        declarations+=len(re.findall(r'^\s*(?:theorem|lemma)\s+',content,re.M))
        for mod in re.findall(r'^import (FalseBridge\.[A-Za-z0-9_.]+)',content,re.M):
            assert (ROOT/'lean'/Path(*mod.split('.'))).with_suffix('.lean').exists(),mod
    challenge=ROOT/'lean/palomar/FalseBridge/Challenge.lean'
    ch=without_comments(challenge.read_text())
    assert re.findall(r'^import (.+)$',ch,re.M)==['Mathlib']
    targets=json.loads((ROOT/'lean/scripts/targets.json').read_text())
    comparator=json.loads((ROOT/'lean/palomar/FalseBridge/comparator.json').read_text())
    expected=['FalseBridgeChallenge.'+t['name'] for t in targets]
    assert comparator['theorem_names']==expected and len(set(expected))==len(expected)
    assert len(re.findall(r'\bsorry\b',ch))==len(targets)
    assert comparator['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    import yaml,jsonschema
    metadata=yaml.safe_load((ROOT/'lean/palomar/FalseBridge/formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata,schema)
    assert [x['lean'] for x in metadata['alignment']['statements']]==expected
    assert metadata['status']['sorry_count']==0
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name']=='FalseBridge'
    assert all(re.fullmatch(r'[0-9a-f]{40}', x['rev']) for x in manifest['packages'])
    assert all(x['note'].endswith('not compiled or kernel-verified.') for x in metadata['alignment']['statements'])
    print(json.dumps({'proof_files_audited':len(files),'proof_declarations':declarations,
                      'independent_matching_targets':len(targets),
                      'intentional_challenge_holes':len(targets),
                      'metadata_schema':'official v0.4','Lean_compilation':'not performed'},indent=2))


if __name__=='__main__':
    main()
