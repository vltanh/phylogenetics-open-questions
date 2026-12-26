#!/usr/bin/env python3
"""Check exact principal signatures and prevent solution imports of the Challenge."""
from pathlib import Path
import re
root=Path(__file__).resolve().parent.parent
names={'partition_gap':'Gap','partition_median_iff':'Gap','partition_essential':'Essential','ultrametric_realization':'Main','median_stability':'Stability','four_counterexample':'Example'}
challenge=(root/'palomar/EssentialMedian/Challenge.lean').read_text()
solution=(root/'palomar/EssentialMedian/Solution.lean').read_text()
def signature(text,name):
    start=re.search(r'^theorem '+re.escape(name)+r'\b',text,re.M).start()
    return text[start:text.index(':= by',start)].strip()
for name,module in names.items():
    lib=(root/f'EssentialMedian/{module}.lean').read_text()
    assert signature(lib,name)==signature(challenge,name)==signature(solution,name),name
for p in list((root/'EssentialMedian').glob('*.lean'))+[root/'palomar/EssentialMedian/Solution.lean']:
    s=p.read_text()
    assert not re.search(r'\bsorry\b|\baxiom\b|\bunsafe\b|\bnative_decide\b',s),p
    assert not re.search(r'^.*import.*\.Challenge',s,re.M),p
print('All six signatures match; solution sources contain no proof holes or unsafe declarations.')
