#!/usr/bin/env python3
"""Rebuild/check the exact Challenge and Solution from the implementation sources."""
from pathlib import Path
import argparse,re,json
ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'five_polynomials':'',
 'small_certificates':'',
 'certificate_nonneg':'p hp x h₀ h₁',
 'small_dominance':'n hn s g hs hg x hx',
 'witness_values':'',
 'five_wicked':'',
 'minimum_taxa':'',
 'pair_region':'x y hx hy',
 'collapsed_margin':'z',
}

def render(solution):
    module = 'RankedForests.Main' if solution else 'RankedForests.Defs'
    text = f'import {module}\n\nnamespace RankedForestsChallenge\n\nopen RankedForests\n\n'
    main=(ROOT/'RankedForests/Main.lean').read_text()
    for name,args in TARGETS.items():
        match=re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by\n',main,re.M)
        if match is None: raise RuntimeError(name)
        text+=match.group(0)
        if solution:
            text += '  exact RankedForests.'+name+(' '+args if args else '')+'\n\n'
        else:text+='  sorry\n\n'
    return text+'end RankedForestsChallenge\n'

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for name,solution in [('Challenge',False),('Solution',True)]:
        path=ROOT/'palomar/RankedForests'/f'{name}.lean'
        expected=render(solution)
        if args.check:
            assert path.read_text()==expected,f'{name} differs from generated definitions or statements'
        else:path.write_text(expected)
    print('Challenge/Solution definitions and all theorem statements synchronized.')
