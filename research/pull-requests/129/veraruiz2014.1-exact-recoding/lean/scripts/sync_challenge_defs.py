#!/usr/bin/env python3
"""Synchronize exact definitions and main signatures without invoking Lean."""
from pathlib import Path
import json
import sys

root = Path(__file__).resolve().parents[1]
targets = [
 ('Main', 'rankOne_rate_matrix', 'x e M he hM hx hsmall hzero'),
 ('Main', 'rankOne_entry_error', 'x e M he hM hx i j'),
 ('Main', 'rankOne_lumpability_iff', 'x e he b'),
 ('Main', 'positive_close_binary_reduction', 'a B η ha hB hBA hη hη1'),
 ('Conditional', 'phylogenetic_exact_conditional_test', 'P b hb hl x observed T u hu hpos'),
]
defs = (root/'Recoding/Defs.lean').read_text()
headers = []
for module, name, args in targets:
    text = (root/f'Recoding/{module}.lean').read_text()
    start = text.index('theorem '+name)
    stop = text.index(':= by',start)
    headers.append((text[start:stop],name,args))
ns = '\nnamespace RecodingChallenge\nopen scoped BigOperators\nopen Recoding\nvariable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]\n\n'
challenge = defs + ns + '\n\n'.join(h+' := by\n  sorry' for h,n,a in headers)+'\n\nend RecodingChallenge\n'
solution = 'import Recoding.Main\nimport Recoding.Conditional\n'+ns+'\n\n'.join(h+' := by\n  exact Recoding.'+n+' '+a for h,n,a in headers)+'\n\nend RecodingChallenge\n'
outputs = {
 root/'palomar/Recoding/Challenge.lean':challenge,
 root/'palomar/Recoding/Solution.lean':solution,
 root/'palomar/Recoding/comparator.json':json.dumps({
  'challenge_module':'Recoding.Challenge','solution_module':'Recoding.Solution',
  'theorem_names':['RecodingChallenge.'+n for h,n,a in headers],
  'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
  'enable_nanoda':True},indent=2)+'\n',
 root/'scripts/Audit.lean':'import Recoding.Main\nimport Recoding.Conditional\n\n'+''.join('#print axioms Recoding.'+n+'\n' for h,n,a in headers),
}
check = '--check' in sys.argv
for path,text in outputs.items():
    if check:
        assert path.read_text()==text, 'Out of sync: '+str(path)
    else:
        path.write_text(text)
print('Exact definitions and five challenge/solution signatures '+('match' if check else 'synchronized')+'. Lean was not compiled.')
