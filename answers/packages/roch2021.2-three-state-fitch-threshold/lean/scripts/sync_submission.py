#!/usr/bin/env python3
"""Regenerate or check the independent statement interface, without Lean compilation."""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('fitch_is_literal','Model','a b','Proposition 2: literal set operation'),
 ('merge_reduction','Model','θ m','Proposition 2: exact finite-law recurrence'),
 ('treeLaw_eq','Model','θ n','Proposition 2: complete exact-leaf experiment'),
 ('accuracy_formula','Model','hn','Proposition 2: uniform-tie accuracy'),
 ('initial_good','Cone','','Lemma 3: exact-leaf initial region'),
 ('good_next','Cone','hθ hθ\' hm','Lemma 3: invariant region'),
 ('trajectory_good','Cone','hθ hθ\' n','Lemma 3: all complete-tree depths'),
 ('signal_next_lower','Cone','hθ hθ\' hw hw\' hm','Lemma 3: global signal lower bound'),
 ('equilibriumData_exists','Algebra','','Definition of constants and Proposition 4'),
 ('equilibrium_fixed','Algebra','hr hr\' hroot θ','Proposition 4: algebraic blind equilibrium'),
 ('perron_identities','Algebra','h','Proposition 4: positive weighted multiplier'),
 ('neutral_entry','Neutral','hθ hθ\' hm hd he','Lemma 5: neutral entry after one step'),
 ('blind_uniform_bound','Neutral','hr hr\' hroot hθ hθ\' hm n','Lemma 5: uniform blind attraction'),
 ('next_close','Lipschitz','hθ hθ\' hε hm hn hclose','Lemma 6: one-step Lipschitz bound'),
 ('iterate_close','Lipschitz','hθ hθ\' hε hm hn hclose k','Lemma 6: finite-step perturbation bound'),
 ('blind_close','Lipschitz','hw hm','Lemma 6: initial shadow error'),
 ('local_signal_growth','Main','hs hθ hθ\' hε hm hbase hsmall','Lemma 7: local signal growth'),
 ('local_signal_nondecrease','Main','hs hθ hθ\' hε hm hbase hsmall hgap','Lemma 7: local barrier'),
 ('scalar_persistence_explicit','Persistence','L K m δ hm hm1 hδ hzero hstep hsmall','Lemma 8: scalar persistence'),
 ('uniform_signal','Main','hs hθ hθ\' hcritical','Theorem 1 proof: uniform signal'),
 ('three_state_reconstruction','Main','hs hθ hθ\' hcritical','Theorem 1: actual exact-leaf reconstruction'),
 ('certificate_valid','Tube','','Proposition 9: finite exact parameter-tube certificate'),
 ('parameter_interval_accuracy','Tube','hlo hhi n','Theorem 10: explicit accuracy below and across linear criticality'),
 ('rational_reconstruction','Strengthened','hlo hhi','Corollary 11: rational sufficient condition'),
 ('linear_boundary_not_necessary','Strengthened','hs','Corollary 12: linear instability is not necessary'),
 ('critical_accuracy','Strengthened','hs n','Corollary 12: reconstruction at linear criticality'),
 ('decay_estimate', 'Strengthened', 'hθ ht n', 'Theorem 13: exponential accuracy bound'),
 ('accuracy_limit', 'Strengthened', 'hθ ht', 'Theorem 13: convergence to chance'),
]


def header(name,module):
    src=(ROOT/f'ThreeStateFitch/{module}.lean').read_text()
    match=re.search(r'(?ms)^(?:lemma|theorem)\s+'+re.escape(name)+r'\b(.*?):= by',src)
    if not match:raise RuntimeError((name,module))
    return 'theorem '+name+match.group(1).rstrip()


def outputs():
    modules = ['Defs', 'PolynomialBox', 'TubeDefs', 'TubeData']
    copies = {}
    for module in modules:
        src = (ROOT / f'ThreeStateFitch/{module}.lean').read_text()
        for dependency in modules:
            src = src.replace('import ThreeStateFitch.' + dependency + '\n',
                              'import ThreeStateFitch.Statement' + dependency + '\n')
        assert all(line == 'import Mathlib' or line.startswith('import ThreeStateFitch.Statement')
                   for line in src.splitlines() if line.startswith('import '))
        copies[f'palomar/ThreeStateFitch/Statement{module}.lean'] = src
    defs = 'import ThreeStateFitch.StatementTubeData\n'
    block='\n\nnamespace ThreeStateFitchChallenge\nopen ThreeStateFitch ThreeStateFitch.Tube\nnoncomputable section\n\n'
    challenge=defs+block
    solution='import ThreeStateFitch.Strengthened\n'+block
    align=[]
    for name,module,args,paper in TARGETS:
        h=header(name,module)
        challenge+=f'/-- {paper}. Intentional standalone challenge placeholder. -/\n{h} := by\n  sorry\n\n'
        qualified='ThreeStateFitch.'+('Tube.' if name=='certificate_valid' else '')+name
        solution+=f'/-- {paper}. -/\n{h} := by\n  exact {qualified}'+(' '+args if args else '')+'\n\n'
        align.append({'paper':paper,'target':name,'module':module})
    challenge+='end\nend ThreeStateFitchChallenge\n'
    solution+='end\nend ThreeStateFitchChallenge\n'
    config={'challenge_module':'ThreeStateFitch.Challenge','solution_module':'ThreeStateFitch.Solution',
            'theorem_names':['ThreeStateFitchChallenge.'+x[0] for x in TARGETS],
            'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
            'enable_nanoda':True}
    audit='import ThreeStateFitch.Strengthened\n\n'+''.join('#print axioms ThreeStateFitch.'+('Tube.' if x[0]=='certificate_valid' else '')+x[0]+'\n' for x in TARGETS)
    return {**copies, 'palomar/ThreeStateFitch/Challenge.lean':challenge,
            'palomar/ThreeStateFitch/Solution.lean':solution,
            'palomar/ThreeStateFitch/comparator.json':json.dumps(config,indent=2)+'\n',
            'scripts/Audit.lean':audit,
            'scripts/target-map.json':json.dumps(align,indent=2)+'\n'}


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    for p,body in outputs().items():
        dest=ROOT/p
        if a.check:
            if not dest.exists() or dest.read_text()!=body:raise SystemExit('stale '+p)
        else:
            dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(body)
    # Only an intentional Challenge may contain admitted proof tokens.
    for src in (ROOT/'ThreeStateFitch').glob('*.lean'):
        text=re.sub(r'/\-.*?\-/','',src.read_text(),flags=re.S)
        text=re.sub(r'--[^\n]*','',text)
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b',text):raise SystemExit('admission '+str(src))
    solution=(ROOT/'palomar/ThreeStateFitch/Solution.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',solution):raise SystemExit('solution admission')
    print('Definition, signature and admission checks passed.')

if __name__=='__main__':main()
