#!/usr/bin/env python3
"""Check that Challenge definitions are copied verbatim from the proof library."""
from pathlib import Path
import argparse
p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
root=Path(__file__).resolve().parents[1]
s=(root/'RatioObstruction/Defs.lean').read_text(); shared=s[s.index('namespace RatioObstruction'):]
c=(root/'palomar/RatioObstruction/Challenge.lean').read_text()
start=c.index('-- BEGIN SHARED DEFINITIONS\n')+len('-- BEGIN SHARED DEFINITIONS\n')
end=c.index('-- END SHARED DEFINITIONS\n')
assert c[start:end]==shared,'Shared definition blocks differ'
print('PASS: Challenge definitions equal Defs.lean byte for byte.')
