#!/usr/bin/env python3
"""Produce independently defined Palomar Challenge and matching Solution targets.

A source-only proof-signature parity check: no claim of Lean elaboration.
"""
import re, json, argparse
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'EvenFive'
TARGETS=[
    ('Core','potential_split','a b'),
    ('Core','energy_telescope','t'),
    ('Inequalities','gap_gt_size','a b ha hb hab hs'),
    ('Inequalities','energy_lower','t'),
    ('Inequalities','global_five_bound','t'),
    ('Extremizers','power_four_bound','h t ht'),
    ('Extremizers','energy_equality_iff_three_extremal','t'),
    ('Extremizers','five_global_with_equality','t'),
    ('Main','finite_even_tree_power_two','h t ht'),
    ('Main','finite_even_tree_triple_power_two','h t ht'),
    ('AllSizes','gap_product_identity','a b'),
    ('AllSizes','gap_nonbalanced_beats_cubic','a b ha hb hn himb'),
    ('AllSizes','even_energy_cubic','e he'),
    ('Main','finite_even_tree_five_all_host_sizes','e t he hn'),
]

def excerpt(filename,start,end):
    s=(BASE/filename).read_text()
    i=s.index(start); j=s.index(end,i)
    return s[i:j].rstrip()

def sig(module,name):
    s=(BASE/(module+'.lean')).read_text()
    pos=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',s)
    if pos is None:raise ValueError(name)
    end=s.index(':= by',pos.start())
    return s[pos.start():end].rstrip()

def build():
    defs=[
        excerpt('Core.lean','inductive RTree where','@[simp] theorem leaves_pos'),
        excerpt('Core.lean','def c2 (n : ℕ)', '@[simp] theorem P_one'),
        excerpt('Core.lean','def penalties : RTree','theorem energy_telescope'),
        excerpt('Core.lean','def threeBase : RTree','@[simp] theorem threeBase_leaves'),
        excerpt('Extremizers.lean','def BalancedAboveFour : RTree','theorem balanced_small'),
        excerpt('Extremizers.lean','def threeBaseFlipped : RTree','private theorem one_is_leaf'),
        excerpt('AllSizes.lean','def IsEven : RTree','theorem BalancedFromFive.small'),
    ]
    ch='import Mathlib\n\n/-! Independent primitive recursive model; target holes are deliberate. -/\nnamespace EvenFive\n\n'+'\n\n'.join(defs)+'\n\nend EvenFive\n\nnamespace EvenFiveChallenge\nopen EvenFive\n\n'
    sol='import EvenFive.Main\n\nnamespace EvenFiveChallenge\nopen EvenFive\n\n'
    for module,name,args in TARGETS:
        st=sig(module,name)
        ch+=st+':= by\n  sorry\n\n'
        sol+=st+':= by\n  exact EvenFive.'+name+(' '+args if args else '')+'\n\n'
    ch+='end EvenFiveChallenge\n';sol+='end EvenFiveChallenge\n'
    cfg={'challenge_module':'EvenFive.Challenge','solution_module':'EvenFive.Solution',
         'theorem_names':['EvenFiveChallenge.'+name for _,name,_ in TARGETS],
         'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
         'enable_nanoda':True}
    audit='import EvenFive.Main\nimport EvenFive.Solution\n\n'+''.join(
        f'#print axioms EvenFive.{name}\n#print axioms EvenFiveChallenge.{name}\n'
        for _,name,_ in TARGETS)
    return {
        'palomar/EvenFive/Challenge.lean':ch,
        'palomar/EvenFive/Solution.lean':sol,
        'palomar/EvenFive/comparator.json':json.dumps(cfg,indent=2)+'\n',
        'scripts/Audit.lean':audit,
    }

def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');args=p.parse_args()
    for name,data in build().items():
        path=ROOT/name
        if args.check:
            assert path.read_text()==data, f'out of sync: {name}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True); path.write_text(data)
    print(len(TARGETS),'exact targets and primitive definitions synchronized')

if __name__=='__main__':main()
