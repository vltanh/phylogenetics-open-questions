#!/usr/bin/env python3
"""Generate/check independent Palomar targets; does not invoke Lean."""
from pathlib import Path
import re,json,sys
root=Path(__file__).resolve().parents[1]
targets={
 'projection_completion':'p u hu a',
 'projection_lower_bound':'p u hu a ha',
 'projection_attained':'p u hu',
 'ray_distance_isLeast':'p u hu',
 'reject_iff_all_ray_points':'u hu p t',
 'dominant_ray_minimum':'u hu p i hi hdom',
 'halfangle_unit':'c',
 'halfangle_bisector':'a b c',
 'halfangle_edge_cell':'a b c hc hb ha',
 'normalTail_hasDerivAt':'x',
 'edgeSquaredCDF_hasDerivAt':'c A B t ht',
 'tailProfile_hasDerivAt':'c w A D x',
 'gaussianRayTail_eq_polar':'u mu t',
 'gaussian_polar_factor':'r theta mx my',
 'exponential_samples_identify':'rates weights hr h',
 'finite_profile_certificate':'c w A D hc hinj hs hv',
 'normal_tail_profile_unique':'c w A D hc hinj hzero',
 'normal_tail_profiles_equal_iff':'c w v A D B E hc hinj',
    }
source='\n'.join((root/'PlanarFan'/f).read_text() for f in ['Geometry.lean','Analysis.lean','Identifiability.lean'])
defs=(root/'PlanarFan/Defs.lean').read_text()
defs=defs[defs.index('abbrev Point'):defs.rindex('end PlanarFan')].strip()
preamble='\nopen scoped BigOperators Topology ENNReal\nopen MeasureTheory Filter\n\nnoncomputable section\nopen scoped Classical\n\nnamespace PlanarFanChallenge\n\n'+defs+'\n\n'
challenge='import Mathlib\n'+preamble
solution='import PlanarFan.Main\n'+preamble
for name,args in targets.items():
 match=re.search(r'^(?:lemma|theorem) '+re.escape(name)+r'\b([\s\S]*?) := by',source,re.M)
 if not match: raise SystemExit(f'missing source signature: {name}')
 sig='theorem '+name+match.group(1)+' := by\n'
 challenge+=sig+'  sorry\n\n'
 solution+=sig+'  exact PlanarFan.'+name+' '+args+'\n\n'
challenge+='end PlanarFanChallenge\n'; solution+='end PlanarFanChallenge\n'
dest=root/'palomar/PlanarFan'
files={'Challenge.lean':challenge,'Solution.lean':solution}
if '--check' in sys.argv:
 for name,value in files.items():
  if (dest/name).read_text()!=value: raise SystemExit(f'out of sync: {name}')
 print(json.dumps({'definitions':'byte-identical','targets':len(targets),'signatures':'identical'}))
else:
 for name,value in files.items(): (dest/name).write_text(value)
 cfg={'challenge_module':'PlanarFan.Challenge','solution_module':'PlanarFan.Solution',
      'theorem_names':['PlanarFanChallenge.'+n for n in targets], 'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
 (dest/'comparator.json').write_text(json.dumps(cfg,indent=2)+'\n')
 audit='import PlanarFan.Solution\n\n'+'\n'.join('#print axioms PlanarFanChallenge.'+n for n in targets)+'\n'
 (root/'scripts/Audit.lean').write_text(audit)
 print(json.dumps({'generated_targets':len(targets)}))
