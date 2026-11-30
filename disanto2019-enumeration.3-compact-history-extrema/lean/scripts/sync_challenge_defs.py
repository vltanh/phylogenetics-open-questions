#!/usr/bin/env python3
"""Static alignment check. This does not elaborate Lean or check its kernel."""
from pathlib import Path
import re
root=Path(__file__).resolve().parents[1]
defs=(root/'CompactExtrema/Defs.lean').read_text()
challenge=(root/'palomar/CompactExtrema/Challenge.lean').read_text()
solution=(root/'palomar/CompactExtrema/Solution.lean').read_text()
assert challenge.startswith(defs+'\nnamespace CompactExtremaChallenge\n')
def signatures(s):
    return {m.group(1):m.group(0).removesuffix(' := by')
            for m in re.finditer(r'theorem ([A-Za-z0-9_]+)\b[\s\S]*? := by',s)}
a,b=signatures(challenge),signatures(solution)
assert a==b, (a.keys(),b.keys())
for f in list((root/'CompactExtrema').glob('*.lean'))+[root/'palomar/CompactExtrema/Solution.lean']:
    text=re.sub(r'/-[\s\S]*?-/','',f.read_text())
    text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\b(sorry|admit|axiom)\b',text), f
print('Definitions match byte-for-byte; all 6 Challenge/Solution signatures match; no solution admissions.')
print('Static source check only: Lean compilation and kernel checks were not run.')
