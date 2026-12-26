#!/usr/bin/env python3
"""Static statement alignment; does not compile Lean or certify kernel validity."""
from pathlib import Path
import re, json
root = Path(__file__).resolve().parents[1]
p = root/'palomar'/'CommonLevelOne'
def statements(path):
    text=path.read_text()
    return [(n, re.sub(r'\s+', ' ', t).strip()) for n,t in
            re.findall(r'^theorem\s+(\w+)\s+(.*?)\s*:= by', text, re.M|re.S)]
a,b=statements(p/'Challenge.lean'),statements(p/'Solution.lean')
assert a==b
assert len(a)==7
for file in list((root/'CommonLevelOne').glob('*.lean'))+[p/'Solution.lean']:
    text=file.read_text()
    code=re.sub(r'/\-.*?\-/|--[^\n]*','',text,flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom)\b',code),file
assert (p/'Challenge.lean').read_text().splitlines()[0]=='import CommonLevelOne.Defs'
assert (root/'CommonLevelOne'/'Defs.lean').read_text().splitlines()[0]=='import Mathlib'
print(json.dumps({'targets':len(a),'statement_texts_identical':True,
                  'proved_files_have_no_placeholders':True,
                  'Lean_compilation':'not run','kernel_verification':'not run'}))
