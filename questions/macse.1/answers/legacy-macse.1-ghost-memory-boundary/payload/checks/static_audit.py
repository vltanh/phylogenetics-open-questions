#!/usr/bin/env python3
"""Static source and official-schema audit. Does not invoke Lean."""
from __future__ import annotations
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml
import jsonschema

ROOT=Path(__file__).resolve().parents[1]


def strip_lean_comments(text):
    out=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i):
            depth+=1;i+=2
        elif depth and text.startswith('-/',i):
            depth-=1;i+=2
        elif depth:
            i+=1
        elif text.startswith('--',i):
            e=text.find('\n',i);i=len(text) if e<0 else e
        else:
            out.append(text[i]);i+=1
    assert depth==0,'unclosed Lean comment'
    return ''.join(out)


def main():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_submission.py'),'--check'],check=True)
    proof_files=list((ROOT/'lean/GhostMemory').glob('*.lean'))+[ROOT/'lean/palomar/GhostMemory/Solution.lean']
    for path in proof_files:
        source=strip_lean_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',source),path
        assert not re.search(r'\b(native_decide|implemented_by)\b',source),path
    challenge=strip_lean_comments((ROOT/'lean/palomar/GhostMemory/Challenge.lean').read_text())
    assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
    cfg=json.loads((ROOT/'lean/palomar/GhostMemory/comparator.json').read_text())
    assert len(re.findall(r'\bsorry\b',challenge))==len(cfg['theorem_names'])==23
    solution=strip_lean_comments((ROOT/'lean/palomar/GhostMemory/Solution.lean').read_text())
    assert re.findall(r'^import (.+)$',solution,re.M)==['Mathlib']
    data=yaml.safe_load((ROOT/'lean/palomar/GhostMemory/formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(data,schema)
    assert [x['lean'] for x in data['alignment']['statements']]==cfg['theorem_names']
    assert data['status']['sorry_count']==0
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(json.dumps({'targets':23,'source_proof_holes':0,'added_axioms':0,
                      'challenge_only_holes':23,'official_schema':'v0.4 passed',
                      'lean_compilation':'not performed','kernel_verification':'not performed',
                      'source_replay':'byte-for-byte synchronized'},indent=2))

if __name__=='__main__':main()
