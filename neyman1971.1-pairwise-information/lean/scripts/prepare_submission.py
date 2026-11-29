#!/usr/bin/env python3
"""Generate a standalone specification and wrappers, or check synchronization."""
from pathlib import Path
import re,json,sys
root=Path(__file__).resolve().parents[1]
ns='PairwiseInformation'
items=[('Fibre','sameSummary_iff','x y'),('Fibre','mem_fibre','x y'),('Fibre','fibre_card','x'),('Fibre','fibre_card_le','x'),('Fibre','fibre_card_sharp','n'),('Fibre','recover_with_one_count','h h0'),('Fibre','small_sample_injective','h hn'),('Fibre','binary_counts_injective','h hx hy'),('Main','pairwise_sufficient_iff','n hn l'),('Main','small_sample_sufficient','n hn l'),('Main','pairwise_sufficient_iff_odds','n hn p hp'),('Main','conditional_weight_formula','s x y hy hs l'),('Information','conditional_fibre_formula','x y h l'),('Information','conditional_KL_formula','s hs x b g')]
defs=(root/ns/'Defs.lean').read_text()
info=(root/ns/'Information.lean').read_text()
extra=info[info.index('noncomputable section'):info.index('theorem reducedWeight_pos')]
head=defs+'\nnamespace '+ns+'\n'+extra+'\nend\n\nend '+ns+'\n\nnamespace '+ns+'Challenge\nopen '+ns+'\n\n'
sol='import '+ns+'.Information\n\nnamespace '+ns+'Challenge\nopen '+ns+'\n\n'
audit='import '+ns+'.Information\nimport '+ns+'.Solution\n\n'
for module,name,args in items:
 src=(root/ns/(module+'.lean')).read_text()
 sig=re.search(r'^theorem '+name+r'\b[\s\S]*? := by',src,re.M).group(0)
 head+=sig+'\n  sorry\n\n'
 sol+=sig+'\n  exact '+ns+'.'+name+' '+args+'\n\n'
 audit+='#print axioms '+ns+'.'+name+'\n#print axioms '+ns+'Challenge.'+name+'\n'
head+='end '+ns+'Challenge\n';sol+='end '+ns+'Challenge\n'
conf={'challenge_module':ns+'.Challenge','solution_module':ns+'.Solution','theorem_names':[ns+'Challenge.'+x[1] for x in items],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
out=root/'palomar'/ns
files={out/'Challenge.lean':head,out/'Solution.lean':sol,out/'comparator.json':json.dumps(conf,indent=2)+'\n',root/'scripts/Audit.lean':audit}
for p,text in files.items():
 if '--check' in sys.argv:
  assert p.read_text()==text,f'out of sync: {p}'
 else:
  p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
print('Submission definitions and theorem signatures synchronized.')
