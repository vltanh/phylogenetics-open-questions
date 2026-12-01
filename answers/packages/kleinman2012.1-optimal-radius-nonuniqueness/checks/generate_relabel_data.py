"""Generate finite swap indices; Lean independently verifies the topology equalities."""
import importlib.util
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('radius_check',ROOT/'checks/verify.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
index={t:i for i,t in enumerate(v.TREES)}
rows=[]
for a in range(6):
 row=[]
 for b in range(6):
  p=list(range(6));p[a],p[b]=p[b],p[a]
  row.append('!['+', '.join(str(index[tuple(sorted(v.relabel_mask(s,p) for s in t))]) for t in v.TREES)+']')
 rows.append('!['+',\n      '.join(row)+']')
text='''import RadiusNonuniqueness.Defs

/-! Finite index data only. Every entry is checked against literal split relabeling. -/
namespace RadiusNonuniqueness

def swappedTree : Taxon → Taxon → TreeId → TreeId :=
  !['''+',\n    '.join(rows)+''']

end RadiusNonuniqueness
'''
(ROOT/'lean/RadiusNonuniqueness/Finite/SwapData.lean').write_text(text)
print('Wrote 36 × 105 swap indices; no proof result is assumed.')
