#!/usr/bin/env python3
"""Check independently copied definitions and exact theorem statement headers."""
from pathlib import Path
import re, json
root=Path(__file__).resolve().parents[1]
source=(root/'FitchCompletion/Defs.lean').read_text()
challenge=(root/'palomar/FitchCompletion/Challenge.lean').read_text()
solution=(root/'palomar/FitchCompletion/Solution.lean').read_text()
assert challenge.startswith(source+'\n'), 'Independent definitions differ from Defs.lean'
def headers(s):
 out={}
 for m in re.finditer(r'^theorem (\w+)\b',s,re.M):
  end=s.index(' := by',m.start())
  out[m.group(1)]=s[m.start():end]
 return out
ch=headers(challenge[len(source):]);so=headers(solution)
assert ch==so, 'Challenge/Solution statement mismatch'
cfg=json.loads((root/'palomar/FitchCompletion/comparator.json').read_text())
assert cfg['theorem_names']==['FitchCompletionChallenge.'+n for n in ch]
assert len(ch)==8
print('PASS: exact independent definitions and all 8 Challenge/Solution statement mappings.')
