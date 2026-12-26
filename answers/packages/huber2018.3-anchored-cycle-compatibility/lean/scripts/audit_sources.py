#!/usr/bin/env python3
"""Static source/header consistency only, not Lean verification."""
import json
import re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
PAL=ROOT/'palomar'/'AnchoredCycle'


def strip(text):
    text=re.sub(r'/-[\s\S]*?-/','',text)
    return re.sub(r'--[^\n]*','',text)


def headers(text):
    text=strip(text)
    out={}
    for m in re.finditer(r'\btheorem\s+(\w+)\b',text):
        end=text.find(':=',m.end())
        out[m.group(1)]=re.sub(r'\s+',' ',text[m.start():end]).strip()
    return out


def main():
    defs=(ROOT/'AnchoredCycle'/'Defs.lean').read_text()
    challenge=(PAL/'Challenge.lean').read_text()
    solution=(PAL/'Solution.lean').read_text()
    assert challenge.startswith(defs)
    assert not re.search(r'^import AnchoredCycle',challenge,re.M)
    cfg=json.loads((PAL/'comparator.json').read_text())
    names=[x.split('.')[-1] for x in cfg['theorem_names']]
    ch,sh=headers(challenge),headers(solution)
    assert set(ch)==set(sh)==set(names)
    files=sorted((ROOT/'AnchoredCycle').glob('*.lean'))
    library={k:v for f in files for k,v in headers(f.read_text()).items()}
    for name in names:
        assert ch[name]==sh[name]==library[name],name
    checked=files+[PAL/'Solution.lean']
    declarations=0
    for path in checked:
        raw=path.read_text();clean=strip(raw)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',clean),path
        assert all(x.rstrip()==x for x in raw.splitlines()),path
        declarations+=len(re.findall(r'(?m)^\s*(?:noncomputable )?(?:def|abbrev|theorem|lemma|structure|inductive)\s',clean))
    placeholders=len(re.findall(r'\bsorry\b',strip(challenge)))
    assert placeholders==len(names)
    manifest=json.loads((ROOT/'lake-manifest.json').read_text())
    assert manifest['name']=='AnchoredCycle'
    result={'status':'passed','kind':'static source consistency; not kernel verification',
            'proof_and_solution_files':len(checked),'declarations':declarations,
            'independent_targets':len(names),'shared_definitions':'identical',
            'challenge_solution_library_headers':'identical','proof_admissions':0,
            'intentional_challenge_placeholders':placeholders,
            'lean_compilation':'not run','comparator':'not run','nanoda':'not run'}
    (ROOT.parent/'checks'/'source_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
