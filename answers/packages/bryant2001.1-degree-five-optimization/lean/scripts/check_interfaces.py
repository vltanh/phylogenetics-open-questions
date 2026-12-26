#!/usr/bin/env python3
"""Static interfaces only: this is deliberately not Lean compilation."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar' / 'DegreeFive'


def shared(text):
    return text.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]


def headers(text):
    return {m.group(1): re.sub(r'\s+',' ',m.group(0)[:-3]).strip()
            for m in re.finditer(r'theorem\s+(\w+)\b[\s\S]*? :=',text)}


def strip_comments(text):
    # Nested Lean block comments, followed by line comments.
    out=[]; depth=0; i=0
    while i<len(text):
        if text[i:i+2]=='/-': depth+=1; i+=2
        elif depth and text[i:i+2]=='-/': depth-=1; i+=2
        elif depth: i+=1
        elif text[i:i+2]=='--':
            i=text.find('\n',i)
            if i<0: break
        else: out.append(text[i]); i+=1
    return ''.join(out)


def main():
    challenge=(PAL/'Challenge.lean').read_text()
    solution=(PAL/'Solution.lean').read_text()
    assert shared(challenge)==shared((LEAN/'DegreeFive/Defs.lean').read_text())
    ch,so=headers(challenge),headers(solution)
    assert ch==so
    library={}
    for path in (LEAN/'DegreeFive').glob('*.lean'):
        library.update(headers(path.read_text()))
    assert all(library[k]==v for k,v in ch.items())
    config=json.loads((PAL/'comparator.json').read_text())
    assert set(config['theorem_names'])=={'DegreeFiveChallenge.'+k for k in ch}
    assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400
    proof_files=list((LEAN/'DegreeFive').glob('*.lean'))+[PAL/'Solution.lean']
    for path in proof_files:
        assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(path.read_text())),path
    all_lean=list(LEAN.rglob('*.lean'))
    assert all(p.read_text().lstrip().startswith('module\n') for p in all_lean)
    receipt={'status':'passed; static source check only','targets':len(ch),'proof_files':len(proof_files),
             'lean_modules':len(all_lean),'challenge_bytes':len(challenge.encode()),
             'challenge_lines':len(challenge.splitlines()),'lean_execution_by_this_check':'not run','documented_compilation':'passed'}
    (ROOT/'checks/source-review.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))


if __name__=='__main__': main()
