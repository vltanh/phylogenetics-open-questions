#!/usr/bin/env python3
"""Copy canonical definitions and theorem signatures; --check detects drift."""
import argparse,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'separation':('Linear','a e g r hg ha hgap hr'),
 'certificate_lower_bound':('Linear','splits r h w l p e hc hl hrun'),
 'five_coverage':('Main',''),
 'caterpillar_coverage':('Main',''),
 'balanced_coverage':('Main',''),
 'first_five_lower':('Main','l p e i hl hbad hrun'),
 'first_caterpillar_lower':('Main','l p e i hl hbad hrun'),
 'first_balanced_lower':('Main','l p e i hl hbad hrun'),
 'five_witness':('Main',''),
 'caterpillar_witness':('Main',''),
 'balanced_witness':('Main',''),
 'five_radius':('Main',''),
 'caterpillar_radius':('Main',''),
 'balanced_radius':('Main',''),
}

def outputs():
 defs=(ROOT/'NJRadius/Defs.lean').read_text()
 cert=(ROOT/'NJRadius/Certificates.lean').read_text().replace('import NJRadius.Defs\n','',1)
 challenge=defs+'\n'+cert+'\nnamespace NJRadiusChallenge\n\nopen NJRadius\n\n'
 solution='import NJRadius.Main\n\nnamespace NJRadiusChallenge\n\nopen NJRadius\n\n'
 for name,(mod,args) in TARGETS.items():
  src=(ROOT/f'NJRadius/{mod}.lean').read_text()
  m=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',src);assert m,name
  end=src.index(':= by',m.start());sig=src[m.start():end].rstrip()
  challenge+=sig+' := by\n  sorry\n\n'
  solution+=sig+' := by\n  exact NJRadius.'+name+(' '+args if args else '')+'\n\n'
 challenge+='end NJRadiusChallenge\n';solution+='end NJRadiusChallenge\n'
 config={'challenge_module':'NJRadius.Challenge','solution_module':'NJRadius.Solution','theorem_names':['NJRadiusChallenge.'+n for n in TARGETS], 'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
 return {'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(config,indent=2)+'\n'}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
 for f,s in outputs().items():
  path=ROOT/'palomar/NJRadius'/f
  if args.check:assert path.read_text()==s,f+' drifted'
  else:path.write_text(s)
 # Proof admissions in Challenge are intentional; implementation and Solution
 # must contain no admissions, custom axioms, native evaluator or unsafe proof.
 for p in list((ROOT/'NJRadius').rglob('*.lean'))+[ROOT/'palomar/NJRadius/Solution.lean']:
  src=p.read_text()
  assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src),str(p)
 print('PASS: 14 literal target interfaces; canonical definitions copied; implementation and Solution admission scan clean')

if __name__=='__main__':main()
