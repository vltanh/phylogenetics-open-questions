"""Balanced lookup views only; Lean proves equality with the original coefficient tables."""
import importlib.util
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('radius_check',ROOT/'checks/verify.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
def balanced(items, variable, start=0):
 if len(items)==1:return items[0]
 mid=len(items)//2
 return f'(if {variable} < {start+mid} then {balanced(items[:mid],variable,start)} else {balanced(items[mid:],variable,start+mid)})'
parts=['import RadiusNonuniqueness.Finite.MixtureTable\n\nnamespace RadiusNonuniqueness\n']
for label,rows in [('Base',v.BASE),('Mixture',v.MIX)]:
 expr=balanced([balanced([str(x) for x in row],'p.val') for row in rows],'t.val')
 parts.append(f'def fast{label}Table (t : TreeId) (p : Fin 36) : ℤ :=\n  {expr}\n')
 parts.append(f'''theorem fast{label}Table_correct : fast{label}Table = {label.lower()}Table := by
  funext t p
  revert p
  fin_cases t <;> decide +kernel
''')
parts.append('end RadiusNonuniqueness\n')
(ROOT/'lean/RadiusNonuniqueness/Finite/FastTables.lean').write_text('\n'.join(parts))
print('Wrote balanced views; original tables and score definitions unchanged.')
