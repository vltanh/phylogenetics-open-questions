#!/usr/bin/env python3
"""Generate/check independent copied definitions and matching target signatures."""
import argparse
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Main','uniform_pair_distances'), ('Main','uniform_triple_costs'),
    ('Interpolation','certificate_sound'), ('Stretch','stretch_witness'),
    ('Interpolation','rounded_closed'), ('Interpolation','potential_cell'),
    ('Main','optimal_edit_count_profiles'), ('Profiles','histories_complete'),
    ('Profiles','histories_nodup'), ('Main','additive_prediction_bound'),
    ('Main','interval_width'), ('Main','no_distance_classifier'),
]
ARGUMENTS = {
    'uniform_pair_distances':'t ht', 'uniform_triple_costs':'t ht',
    'certificate_sound':'n t mode w V hn ht hV h',
    'stretch_witness':'n t mode w p ms ht hs',
    'rounded_closed':'n t c u r ht hc hu hr',
    'potential_cell':'n t V c r o ht hc hr hs',
    'optimal_edit_count_profiles':'', 'histories_complete':'h',
    'histories_nodup':'xs ys', 'additive_prediction_bound':'t q',
    'interval_width':'t lo hi hl hh', 'no_distance_classifier':'t f',
}


def signature(module, name):
    src = (ROOT/'TriplePrediction'/f'{module}.lean').read_text()
    if name == 'histories_nodup':
        return 'theorem histories_nodup (xs ys : List Bool) : (histories xs ys).Nodup'
    m = re.search(r'^theorem '+name+r'\b([\s\S]*?)\s*:= by', src, re.M)
    assert m, name
    return ('theorem '+name+m.group(1)).rstrip()


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    defs=(ROOT/'TriplePrediction/Defs.lean').read_text()
    headers='\nnamespace TriplePredictionChallenge\nopen TriplePrediction\n\n'
    challenge=defs+headers
    solution='import TriplePrediction.Main\n'+headers
    for module,name in TARGETS:
        sig=signature(module,name)
        challenge+=sig+' := by\n  sorry\n\n'
        solution+=sig+' := by\n  exact TriplePrediction.'+name+' '+ARGUMENTS[name]+'\n\n'
    challenge+='end TriplePredictionChallenge\n'
    solution+='end TriplePredictionChallenge\n'
    files={'palomar/TriplePrediction/Challenge.lean':challenge,
           'palomar/TriplePrediction/Solution.lean':solution}
    comparator={
        'challenge_module':'TriplePrediction.Challenge',
        'solution_module':'TriplePrediction.Solution',
        'theorem_names':['TriplePredictionChallenge.'+n for _,n in TARGETS],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True,
    }
    files['palomar/TriplePrediction/comparator.json']=json.dumps(comparator,indent=2)+'\n'
    audit='import TriplePrediction.Main\n\n'
    for _,name in TARGETS:
        audit+='#print axioms TriplePrediction.'+name+'\n'
    files['scripts/Audit.lean']=audit
    for path,content in files.items():
        p=ROOT/path
        if args.check:
            assert p.read_text()==content, f'Generated source drift: {path}'
        else:p.write_text(content)
    for p in (ROOT/'TriplePrediction').glob('*.lean'):
        assert not re.search(r'\b(sorry|admit|native_decide)\b',p.read_text()),p
        assert not re.search(r'^\s*axiom\b',p.read_text(),re.M),p
    print(f'{len(TARGETS)} independent signatures and copied definitions match; no proof admissions found.')


if __name__=='__main__':main()
