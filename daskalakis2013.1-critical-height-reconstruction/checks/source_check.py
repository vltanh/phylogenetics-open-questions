#!/usr/bin/env python3
"""Static package checks; intentionally does not run Lean."""
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml
import jsonschema

ROOT=Path(__file__).resolve().parents[1]


def strip_comments(text):
    out=[]; i=0; depth=0; string=False
    while i<len(text):
        if depth:
            if text.startswith('/-',i): depth+=1; i+=2
            elif text.startswith('-/',i): depth-=1; i+=2
            else: i+=1
        elif string:
            if text[i]=='\\': i+=2
            elif text[i]=='"': string=False; i+=1
            else: i+=1
        elif text.startswith('/-',i): depth=1; i+=2
        elif text.startswith('--',i):
            stop=text.find('\n',i)
            i=len(text) if stop<0 else stop
        elif text[i]=='"': string=True; i+=1
        else: out.append(text[i]); i+=1
    if depth or string: raise AssertionError('unclosed comment/string in Lean source')
    return ''.join(out)


def main():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/build_submission.py'),'--check'],check=True)
    proof_files=list((ROOT/'lean/CriticalHeight').glob('*.lean'))+[ROOT/'lean/palomar/CriticalHeight/Solution.lean']
    pattern=re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')
    for path in proof_files:
        match=pattern.search(strip_comments(path.read_text()))
        if match: raise AssertionError(f'forbidden proof token {match[0]} in {path}')
    challenge=strip_comments((ROOT/'lean/palomar/CriticalHeight/Challenge.lean').read_text())
    config=json.loads((ROOT/'lean/palomar/CriticalHeight/comparator.json').read_text())
    assert len(re.findall(r'\bsorry\b',challenge))==len(config['theorem_names'])==43
    assert config['definition_names']==[], 'this project has no definition holes'
    assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    assert 'import CriticalHeight' not in challenge
    metadata=yaml.safe_load((ROOT/'lean/palomar/CriticalHeight/formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata,schema)
    assert len(metadata['alignment']['statements'])==43
    assert all(x['status']=='proof-draft-uncompiled' for x in metadata['alignment']['statements'])
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert manifest['name']=='CriticalHeight'
    print(f'Passed source/placeholder, schema and pinned-dependency checks for {len(proof_files)} files and 43 targets. Lean was not run.')


if __name__=='__main__': main()
