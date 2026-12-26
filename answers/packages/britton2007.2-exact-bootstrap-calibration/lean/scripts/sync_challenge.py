#!/usr/bin/env python3
"""Regenerate specification/signature wrappers from the canonical source draft."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[2]
lib=root/'lean/BootstrapCalibration'
pal=root/'lean/palomar/BootstrapCalibration'
targets=json.loads((root/'checks/targets.json').read_text())
alltext='\n'.join(p.read_text() for p in sorted(lib.glob('*.lean')))
headers={m.group(1):m.group(0).split(' := by')[0]
         for m in re.finditer(r'theorem\s+(\w+)[\s\S]*? := by',alltext)}
end='\nend\nend BootstrapCalibrationChallenge\n'
challenge='import BootstrapCalibration.Defs\n\nnamespace BootstrapCalibrationChallenge\n\nopen BootstrapCalibration Finset\n\nnoncomputable section\n\n'
challenge+='\n\n'.join(headers[t]+' := by\n  sorry' for t in targets)+end
(pal/'Challenge.lean').write_text(challenge)
solution='import BootstrapCalibration.Main\n\nnamespace BootstrapCalibrationChallenge\n\nopen Finset\nopen BootstrapCalibration\nnoncomputable section\n\n'
solution+='\n\n'.join(headers[t]+' := by\n  apply BootstrapCalibration.'+t+' <;> assumption' for t in targets)
solution+=end
(pal/'Solution.lean').write_text(solution)
conf={'challenge_module':'BootstrapCalibration.Challenge','solution_module':'BootstrapCalibration.Solution',
      'theorem_names':['BootstrapCalibrationChallenge.'+t for t in targets],'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(pal/'comparator.json').write_text(json.dumps(conf,indent=2)+'\n')
print('Synchronized',len(targets),'targets')
