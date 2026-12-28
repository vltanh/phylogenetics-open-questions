#!/usr/bin/env python3
"""Regenerate standalone Challenge and exact typed Solution wrappers."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
ARGS = {
'message_bounds':'p hp H hH x',
'dominant_leaf':'pa pb pc ha0 ha1 hb0 hb1 hc0 hc1 hdom H hH hs a b',
'extreme_likelihoods':'pa pb pc a',
'dominance_iff':'pa pb pc ha0 ha1 hb0 hb1 hc0 hc1 a',
'mass_total':'p1 p2 pb pq',
'mass_nonnegative':'p1 p2 pb pq h1 h2 hb hq z',
'actual_correlations':'p1 p2 pb pq',
'actual_path_distances':'s t b p',
'strict_wrong_edge':'s t b p ht',
'rational_copying_example':'',
'calibrated_shift':'w d hw t',
'calibrated_le':'w d observed hw t htri',
'inside_exact':'p h L s wu da oa wv db ob hwu hwv',
'left_excluded':'p h L s wu da oa wv db ob hwu hwv hoa',
'right_excluded':'p h L s wu da oa wv db ob hwu hwv hob',
'interior_iff':'r p h L s wu da oa wv db ob hwu hwv hoa hob hs',
'calibrated_interval':'α c lo hi hα hlo hlc hch',
'foot_enclosure':'L Du Dv ulo uhi vlo vhi hu hv',
'certified_region':'r p h L s lo hi wu da oa wv db ob hwu hwv hoa hob hs henc hcert',
'margin_recovery':'L x xhat ε hε herr hmargin',
'soft_bounded':'w z hw hs hz',
}

def headers():
    output={}
    for name in ['Obstruction','Certificate']:
        text=(ROOT/'LSHDependence'/f'{name}.lean').read_text()
        for m in re.finditer(r'^theorem\s+(\w+)([\s\S]*?)\s*:= by',text,re.M):
            output[m[1]]=m[0].removesuffix(':= by').rstrip()
    assert set(output)==set(ARGS)
    return output

def generate(check=False):
    defs=(ROOT/'LSHDependence/Defs.lean').read_text()
    block=defs.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]
    hs=headers()
    prefix='module\npublic import Mathlib\n\n@[expose] public section\nnoncomputable section\nopen scoped BigOperators\n\n'
    namespace='\nnamespace LSHDependenceChallenge\nopen LSHDependence\nvariable {ι κ : Type*} [Fintype ι] [Fintype κ]\n\n'
    challenge=prefix+'-- BEGIN SHARED DEFINITIONS\n'+block+'-- END SHARED DEFINITIONS\n'+namespace
    solution='module\npublic import LSHDependence.Main\n\n@[expose] public section\nnoncomputable section\nopen scoped BigOperators\n'+namespace
    for name,args in ARGS.items():
        challenge+=hs[name]+' := by\n  sorry\n\n'
        solution+=hs[name]+' := by\n  exact LSHDependence.'+name+(' '+args if args else '')+'\n\n'
    target=ROOT/'palomar/LSHDependence'
    generated = {
        target/'Challenge.lean': challenge+'end LSHDependenceChallenge\n',
        target/'Solution.lean': solution+'end LSHDependenceChallenge\n',
    }
    definition_names=['LSHDependence.'+m[1] for m in re.finditer(r'^(?:def|abbrev|inductive)\s+(\w+)',block,re.M)]
    generated[target/'comparator.json'] = json.dumps({
        'challenge_module':'LSHDependence.Challenge','solution_module':'LSHDependence.Solution',
        'theorem_names':['LSHDependenceChallenge.'+n for n in ARGS],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True},indent=2)+'\n'
    for path, content in generated.items():
        if check:
            assert path.read_text() == content, f'out-of-date interface: {path}'
        else:
            path.write_text(content)
    action = 'Checked' if check else 'Wrote'
    print(f'{action} {len(ARGS)} theorem targets and {len(definition_names)} shared concrete definitions')

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='check without writing files')
    generate(parser.parse_args().check)
