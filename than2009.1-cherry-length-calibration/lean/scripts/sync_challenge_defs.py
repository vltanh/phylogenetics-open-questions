#!/usr/bin/env python3
"""Generate/check independent Challenge definitions and exact target signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[2]
ARGS = {
    'rootProcess_eq': 'm hm',
    'root_recurrence': 'm hm',
    'potential_identity': 'm k hm hm1',
    'potential_nonnegative': 'm k hm hk hkm',
    'one_step_lower': 'hm hk hkm ha hb hw hMerge hWait',
    'one_step_upper': 'hk ha hb hw hMerge hWait',
    'continuation_bounds': 'h',
    'continuation_range': 'm hm p',
    'score_bounds': 'h hx',
    'survival_interval': 'm hm mu x hx',
    'log_length_interval': 'h ht hmu',
    'width_factor': 'm',
    'log_width': 'm hm',
    'staggered_bounds': 'm hm z hz0 hz1',
    'staggered_mean': 'm x z',
    'staggered_attains': 'm hm p hl hu',
    'staggered_exp_parameters': 'z hz0 hz1',
    'confidence_transfer': 'hm hp hx hmu hlo hhi',
    'balanced_relation': 'x y',
    'collision_parameters': '',
    'collision_all_samples': 'bs',
}


def generated():
    defs = (ROOT/'lean/CherryCalibration/Defs.lean').read_text()
    main = (ROOT/'lean/CherryCalibration/Main.lean').read_text()
    headers = {name: 'theorem '+name+body for name, body in
               re.findall(r'^theorem (\w+)([\s\S]*?) := by\n', main, re.M)}
    challenge = defs+'\nnamespace CherryCalibrationChallenge\nopen CherryCalibration\n\n'
    solution = 'import CherryCalibration.Main\n\nnamespace CherryCalibrationChallenge\nopen CherryCalibration\n\n'
    for t, args in ARGS.items():
        challenge += headers[t]+' := by\n  sorry\n\n'
        solution += headers[t]+' := by\n  exact CherryCalibration.'+t+(' '+args if args else '')+'\n\n'
    challenge += 'end CherryCalibrationChallenge\n'
    solution += 'end CherryCalibrationChallenge\n'
    conf = dict(challenge_module='CherryCalibration.Challenge', solution_module='CherryCalibration.Solution',
                theorem_names=['CherryCalibrationChallenge.'+t for t in ARGS], definition_names=[],
                permitted_axioms=['propext','Quot.sound','Classical.choice'], enable_nanoda=True)
    return {
        'lean/palomar/CherryCalibration/Challenge.lean': challenge,
        'lean/palomar/CherryCalibration/Solution.lean': solution,
        'lean/palomar/CherryCalibration/comparator.json': json.dumps(conf,indent=2)+'\n',
        'lean/scripts/Audit.lean': 'import CherryCalibration.Main\n\n'+''.join('#print axioms CherryCalibration.'+t+'\n' for t in ARGS),
        'checks/targets.json': json.dumps(list(ARGS),indent=2)+'\n',
    }


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    for path, value in generated().items():
        p=ROOT/path
        if args.check:
            assert p.read_text()==value, f'Unsynchronized: {path}'
        else:
            p.write_text(value)
    for path in list((ROOT/'lean/CherryCalibration').glob('*.lean'))+[ROOT/'lean/palomar/CherryCalibration/Solution.lean']:
        source=re.sub(r'/\-[\s\S]*?\-/','',path.read_text())
        source=re.sub(r'--[^\n]*','',source)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool)\b',source),path
    print(f'{len(ARGS)} exact target signatures and canonical definitions; no proof admissions/custom axioms.')


if __name__=='__main__':
    main()
