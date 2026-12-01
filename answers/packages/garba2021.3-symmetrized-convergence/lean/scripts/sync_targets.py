#!/usr/bin/env python3
"""Generate/check independent Challenge, Solution signatures, and audit targets."""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[2]
ARGS={
 'rapid_ge':'hb hb1','normal_bounds':'hb hb4','ratio_bounds':'hb hb4',
 'ratio_strict':'ht ht8','wedge_pos':'ht ht8','not_collinear':'ht ht8',
 'not_covariant_collinear':'ht ht8','clock_wedge_pos':'ht ht8 hs',
 'hasDerivAt_rapid':'hb0 hb1','hasDerivAt_normal':'hb0 hb1',
 'hasDerivAt_metricCoefficient_zero':'',
 'field_hasDerivAt':'hb0 hb1 hx0 hy0 hx hy',
 'derivative_wedge_pos':'hb hb8 hx₁0 hy₁0 hx₂0 hy₂0 hx₁ hy₁ hx₂ hy₂',
 'one_step_error':'Φ x y xnext ynext happrox hstable href',
 'finite_error_bound':'hq hδ h0 hstep',
 'mesh_error_bound':'hL hD hh hT hm h0 hstep',
}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    opts=parser.parse_args()
    alignment=json.loads((ROOT/'checks/alignment.json').read_text())
    names=[n for group in alignment.values() for n in group]
    source='\n'.join(p.read_text() for p in sorted((ROOT/'lean/PursuitJet').glob('*.lean')))
    headers=[]
    for name in names:
        m=re.search(r'^theorem '+name+r'\b[\s\S]*?:=\s*',source,re.M)
        assert m,name
        headers.append(m.group(0))
    defs=(ROOT/'lean/PursuitJet/Defs.lean').read_text()
    begin='-- BEGIN SHARED DEFINITIONS'
    end='-- END SHARED DEFINITIONS'
    block=defs[defs.index(begin):defs.index(end)+len(end)]
    challenge='import Mathlib\n\n'+block+'\n\nnamespace PursuitJetChallenge\nopen PursuitJet\n\n'
    challenge+='\n\n'.join(h+'by\n  sorry' for h in headers)+'\n\nend PursuitJetChallenge\n'
    solution='import PursuitJet.Main\n\nnamespace PursuitJetChallenge\nopen PursuitJet\n\n'
    solution+='\n\n'.join(h+'by\n  exact PursuitJet.'+n+(' '+ARGS[n] if ARGS[n] else '')
                          for n,h in zip(names,headers))+'\n\nend PursuitJetChallenge\n'
    config={'challenge_module':'PursuitJet.Challenge','solution_module':'PursuitJet.Solution',
            'theorem_names':['PursuitJetChallenge.'+n for n in names],
            'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
            'enable_nanoda':True}
    outputs={
      'lean/palomar/PursuitJet/Challenge.lean':challenge,
      'lean/palomar/PursuitJet/Solution.lean':solution,
      'lean/palomar/PursuitJet/comparator.json':json.dumps(config,indent=2)+'\n',
      'lean/scripts/Audit.lean':'import PursuitJet.Main\n\n'+
          '\n'.join('#print axioms PursuitJet.'+n for n in names)+'\n',
    }
    for rel,text in outputs.items():
        p=ROOT/rel
        if opts.check:
            assert p.read_text()==text,rel
        else:
            p.write_text(text)
    print(f'{len(names)} targets: exact definitions, signatures and audit lists agree.')


if __name__=='__main__':
    main()
