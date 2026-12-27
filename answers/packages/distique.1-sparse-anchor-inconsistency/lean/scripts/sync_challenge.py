#!/usr/bin/env python3
"""Copy only definitions and theorem signatures; never imports a solution in Challenge."""
from pathlib import Path
import re,json,sys
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Anchors','prefix_quartets'),('Anchors','prefix_length'),
 ('Anchors','anchor_incidence'),('Anchors','eligible_card'),('Anchors','epsilon_positive'),
 ('Transform','transformed_eq_neg_log'),('Transform','f_increment'),('Transform','transformed_increment'),
 ('Anchors','average_zero_eq_base'),('Scores','base_row'),('Scores','first_base_gap'),
 ('Scores','joined_row'),('Scores','gamma_bound'),('Scores','second_base_gap'),
 ('Anchors','average_near_zero'),('Stability','nj_near'),('Stability','join_near'),
 ('Main','first_positive_gap'),('Main','second_positive_gap'),('Main','nj_choices'),
 ('Main','wrong_quartets'),('Main','all_completions_wrong'),('Main','population_counterexample')]

def definitions():
 s=(ROOT/'Distique/Defs.lean').read_text()
 return s.split('namespace Distique\n',1)[1].rsplit('\nend\nend Distique',1)[0]

def header(module,name):
 s=(ROOT/'Distique'/f'{module}.lean').read_text()
 m=re.search(r'^theorem '+re.escape(name)+r'\b([\s\S]*?) := by',s,re.M)
 if not m:raise ValueError(name)
 return 'theorem '+name+m.group(1)

def binders(h):
 pos=h.index(' ',len('theorem '))+1
 out=[]
 while pos<len(h):
  while pos<len(h) and h[pos].isspace():pos+=1
  if pos==len(h) or h[pos]==':':break
  opening=h[pos];assert opening in '{(',h[pos:]
  stack=[opening];j=pos+1
  while stack:
   c=h[j]
   if c in '({[':stack.append(c)
   elif c in ')}]':stack.pop()
   j+=1
  inside=h[pos+1:j-1];names=inside.split(':',1)[0].strip().split()
  assert all(re.fullmatch(r'\w+',n) for n in names),names
  out+=names;pos=j
 return out

def generate():
 pre='namespace DistiqueChallenge\n'+definitions()+'\n\n'
 challenge='import Mathlib\n\n/-! Independent specification; intentional target holes only. -/\n'+pre
 solution='import Distique.Main\n\n/-! Identical statements and definitions; proof terms from the library. -/\n'+pre
 for module,name in TARGETS:
  h=header(module,name)
  challenge+=h+' := by\n  sorry\n\n'
  solution+=h+' := by\n  exact @Distique.'+name+' '+ ' '.join(binders(h))+'\n\n'
 challenge+='end\nend DistiqueChallenge\n';solution+='end\nend DistiqueChallenge\n'
 config={'challenge_module':'Distique.Challenge','solution_module':'Distique.Solution',
   'theorem_names':['DistiqueChallenge.'+n for _,n in TARGETS],
   'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
 out={'palomar/Distique/Challenge.lean':challenge,'palomar/Distique/Solution.lean':solution,
      'palomar/Distique/comparator.json':json.dumps(config,indent=2)+'\n',
      'scripts/Audit.lean':'import Distique.Main\nimport Distique.Solution\n\n'+''.join('#print axioms Distique.'+n+'\n#print axioms DistiqueChallenge.'+n+'\n' for _,n in TARGETS)}
 check='--check' in sys.argv
 for path,data in out.items():
  p=ROOT/path
  if check:
   assert p.exists() and p.read_text()==data,f'Out-of-sync: {path}'
  else:p.parent.mkdir(parents=True,exist_ok=True);p.write_text(data)
 print(('Checked' if check else 'Wrote')+f' {len(TARGETS)} exact statements and canonical definition copies.')
if __name__=='__main__':generate()
