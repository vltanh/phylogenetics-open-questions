#!/usr/bin/env python3
"""Generate/check independent Challenge definitions and exact Solution signatures."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Complete','leaves_complete','h'),
 ('Complete','stars_complete','h'),
 ('Complete','copies_complete','h'),
 ('Complete','perfect_iff_complete','T'),
 ('Branches','branch_bound','T N hsmall'),
 ('Branches','branch_equality','T N hsmall'),
 ('Centroid','reachable_total','h'),
 ('Centroid','reachable_value','h'),
 ('Centroid','centroid','C'),
 ('Quartic','central_quartic_stability',"N a b c d ha hb hc hd hs ha' hb' hc' hd'"),
 ('Quartic','central_quartic_eq_iff',"N a b c d ha hb hc hd hs ha' hb' hc' hd'"),
 ('Main','tree_bound','T'),
 ('Main','tree_equality','T'),
 ('Main','equality_leaf_counts','T he'),
 ('Complete','extremal_leaves','h'),
 ('Complete','extremal_copies','h'),
 ('Limits','extremal_size_tendsto',''),
 ('Limits','extremal_density_limit',''),
 ('Limits','ternary_inducibility',''),
]

def signature(module,name):
    text=(ROOT/'QFour'/f'{module}.lean').read_text()
    start=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',text).start()
    end=re.search(r':=\s*by\b',text[start:]).start()+start
    return text[start:end].rstrip()

def generated():
    definitions=(ROOT/'QFour'/'Defs.lean').read_text().split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0].strip()
    ch='import Mathlib\n\n/-! Independent mathematical challenge. Its intentional holes are excluded from the proof audit. -/\n\n-- BEGIN SHARED DEFINITIONS\n'+definitions+'\n-- END SHARED DEFINITIONS\n\nnamespace QFourChallenge\nopen QFour\nopen Filter\nopen scoped BigOperators\n\n'
    sol='import QFour.Limits\n\n/-! Exact Challenge signatures, proved solely from the source library. -/\nnamespace QFourChallenge\nopen QFour\nopen Filter\nopen scoped BigOperators\n\n'
    for module,name,args in TARGETS:
        sig=signature(module,name)
        ch+=sig+' := by\n  sorry\n\n'
        sol+=sig+' := by\n  exact QFour.'+name+(' '+args if args else '')+'\n\n'
    ch+='end QFourChallenge\n'
    sol+='end QFourChallenge\n'
    audit='import QFour.Limits\nimport QFour.Solution\n\n'
    for _,name,_ in TARGETS:
        audit+=f'#print axioms QFour.{name}\n#print axioms QFourChallenge.{name}\n'
    cfg={'challenge_module':'QFour.Challenge','solution_module':'QFour.Solution',
      'theorem_names':['QFourChallenge.'+name for _,name,_ in TARGETS],
      'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
    return {'palomar/QFour/Challenge.lean':ch,'palomar/QFour/Solution.lean':sol,
      'palomar/QFour/comparator.json':json.dumps(cfg,indent=2)+'\n','scripts/Audit.lean':audit}

def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');args=p.parse_args()
    for name,content in generated().items():
        path=ROOT/name
        if args.check:
            assert path.read_text()==content, f'out of sync: {name}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    print(f'{len(TARGETS)} exact target signatures and independent shared definitions synchronized')
if __name__=='__main__':main()
