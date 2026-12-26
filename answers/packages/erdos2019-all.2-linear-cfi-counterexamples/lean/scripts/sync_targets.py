#!/usr/bin/env python3
"""Synchronize independent primitive definitions and exact public theorem statements."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Connectivity','graph_connected','c'),
 ('Connectivity','internal_edge_bypass','c u w hadj hu hw'),
 ('Counts','degree_by_label','c u'),
 ('Counts','vertex_count','m'),
 ('Counts','label_count','m'),
 ('Counts','edge_count','c'),
 ('Counts','linear_excess','c'),
 ('Local','local_card_switch',''),
 ('Cards','suppressed_edge_is_new','c x u v huv hu hv'),
 ('Switch','all_leaf_cards_isomorphic','m'),
 ('Nonisomorphism','no_leaf_iso','m'),
 ('Main','binary_network','c'),
 ('Main','other_label_survives','x y hxy'),
 ('Main','linear_counterexamples','m'),
 ('Main','every_leaf_count','r hr'),
]
def signature(module,name):
    text=(ROOT/'LinearCFI'/f'{module}.lean').read_text()
    found=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',text)
    assert found,(module,name)
    start=found.start()
    end=re.search(r':=|\swhere\s*\n',text[start:]).start()+start
    return text[start:end].rstrip()
def generated():
    definitions=[]
    for module in ('Defs','CardDefs'):
        text=(ROOT/'LinearCFI'/f'{module}.lean').read_text()
        definitions.append(re.sub(r'^import[^\n]*\n','',text,flags=re.M).strip())
    ch='import Mathlib\n\n/-! Independent challenge; only its fifteen target holes are intentional. -/\n\n-- BEGIN SHARED DEFINITIONS\n'+'\n\n'.join(definitions)+'\n-- END SHARED DEFINITIONS\n\nnamespace LinearCFIChallenge\nopen LinearCFI\nopen scoped BigOperators\nvariable {m : ℕ}\n\n'
    sol='import LinearCFI.Main\n\n/-! Exact challenge signatures; proofs from the source library. -/\nnamespace LinearCFIChallenge\nopen LinearCFI\nopen scoped BigOperators\nvariable {m : ℕ}\n\n'
    for module,name,args in TARGETS:
        sig=signature(module,name)
        ch+=sig+' := by\n  sorry\n\n'
        sol+=sig+' := by\n  exact LinearCFI.'+name+(' '+args if args else '')+'\n\n'
    ch+='end LinearCFIChallenge\n';sol+='end LinearCFIChallenge\n'
    audit='import LinearCFI.Main\nimport LinearCFI.Solution\n\n'
    for _,name,_ in TARGETS:
        audit+=f'#print axioms LinearCFI.{name}\n#print axioms LinearCFIChallenge.{name}\n'
    cfg={'challenge_module':'LinearCFI.Challenge','solution_module':'LinearCFI.Solution',
      'theorem_names':['LinearCFIChallenge.'+name for _,name,_ in TARGETS],
      'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
    return {'palomar/LinearCFI/Challenge.lean':ch,'palomar/LinearCFI/Solution.lean':sol,
      'palomar/LinearCFI/comparator.json':json.dumps(cfg,indent=2)+'\n','scripts/Audit.lean':audit}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    for name,content in generated().items():
        path=ROOT/name
        if a.check:assert path.read_text()==content,f'out of sync: {name}'
        else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    print(f'{len(TARGETS)} exact theorem signatures and independent primitive definitions synchronized')
if __name__=='__main__':main()
