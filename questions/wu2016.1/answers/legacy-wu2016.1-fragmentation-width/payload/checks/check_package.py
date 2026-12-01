#!/usr/bin/env python3
"""Static fidelity checks. This does not parse or compile Lean proofs."""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'


def strip_comments(text):
    # Lean block comments can nest.
    out=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2;continue
        if depth and text.startswith('-/',i):depth-=1;i+=2;continue
        if depth:i+=1;continue
        if text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j;continue
        out.append(text[i]);i+=1
    if depth:raise AssertionError('Unclosed Lean block comment')
    return ''.join(out)


def headers(text):
    pattern=r'^theorem\s+([A-Za-z0-9_]+)\s+([\s\S]*?)\s*:=\s*by'
    return {m.group(1):' '.join(m.group(0).split()) for m in re.finditer(pattern,text,re.M)}


def main():
    subprocess.run([sys.executable,str(LEAN/'scripts/sync_challenge_defs.py'),'--check'],check=True)
    folder=LEAN/'palomar/Fragmentation'
    challenge=(folder/'Challenge.lean').read_text()
    solution=(folder/'Solution.lean').read_text()
    assert headers(challenge)==headers(solution),'Challenge/Solution statement mismatch'
    config=json.loads((folder/'comparator.json').read_text())
    expected={'FragmentationChallenge.'+name for name in headers(challenge)}
    assert set(config['theorem_names'])==expected
    assert len(expected)==11
    assert 'import Fragmentation.' not in challenge
    checked=0
    for path in [*(LEAN/'Fragmentation').glob('*.lean'),folder/'Solution.lean']:
        code=strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit)\b',code),path
        assert not re.search(r'^\s*(axiom|opaque)\s',code,re.M),path
        for module in re.findall(r'^import\s+(Fragmentation\.[A-Za-z0-9_.]+)',code,re.M):
            assert (LEAN/(module.replace('.','/')+'.lean')).exists(),module
        checked+=1
    manifest=json.loads((LEAN/'lake-manifest.json').read_text())
    assert manifest['name']=='Fragmentation'
    assert (ROOT/'docs/paper.tex').exists()
    result={'status':'passed','solution_modules_checked':checked,
            'matching_challenge_statements':len(expected),
            'definitions':'byte-identical shared block',
            'proof_holes_outside_challenge':0,
            'lean_compilation':'not run'}
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__':
    result=main()
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
