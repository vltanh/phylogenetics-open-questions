#!/usr/bin/env python3
from pathlib import Path
import re
root = Path(__file__).resolve().parents[1]
defs = (root / 'TropicalConsensus/Defs.lean').read_text().strip()
challenge = (root / 'palomar/TropicalConsensus/Challenge.lean').read_text()
solution = (root / 'palomar/TropicalConsensus/Solution.lean').read_text()
assert challenge.startswith(defs), 'Challenge definitions differ from Defs.lean'
pattern = r'theorem\s+(\w+)([\s\S]*?):= by'
a = re.findall(pattern, challenge)
b = re.findall(pattern, solution)
assert a == b, 'Challenge/Solution statement mismatch'
assert len(a) == 11
assert len(re.findall(r'\bsorry\b', challenge)) == 11
for file in (root / 'TropicalConsensus').glob('*.lean'):
 assert not re.search(r'\b(sorry|admit|axiom)\b', file.read_text()), file
assert not re.search(r'\b(sorry|admit|axiom)\b', solution)
print('Definitions identical; all 11 statements identical; no proof placeholders outside Challenge.')
