#!/usr/bin/env python3
"""Generate independent Challenge and exact full-source Solution replay.

No Lean process is launched. --check verifies byte-for-byte synchronization.
Intentional sorry holes occur only in the challenge targets.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Main', 'Ordinary', 'Merge']
TARGETS = [
    'private_event', 'run_program', 'score_projection', 'run_append', 'score_append',
    'continuation_iff', 'canonical_card', 'memory_card_lower', 'positive_card',
    'pair_card', 'supported_card', 'cross_profile_card', 'no_fixed_window',
    'ordinary_reachable_iff', 'ordinary_no_strict_cycle',
    'mergeScore_decomposition', 'bestMerge_le', 'bestMerge_attained',
    'bestMerge_exact', 'bestMerge_canonical', 'profileMerge_exact',
    'within_left_events', 'within_right_events',
]
# These lemmas justify the indices in the shared pair embeddings.
MODEL_LEMMAS = {'castAddPairOrder', 'natAddPairOrder'}
# These construction helpers are not part of any target's statement and may
# depend on proved helper lemmas; the independent Challenge does not expose them.
OMIT_DEFS = {'optimalMemory', 'pairSigmaEquiv'}
DECL = re.compile(r'^(?:(private) )?(theorem|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z_0-9]*)\b', re.M)


def declarations(text):
    starts = list(DECL.finditer(text))
    for k, start in enumerate(starts):
        end = starts[k+1].start() if k+1<len(starts) else len(text)
        block=text[start.start():end]
        # Top-level section closing commands and preceding prose comments do not
        # belong to a declaration. We omit terminal comments as documentation is
        # already in the library files and paper.
        boundary=re.search(r'^end(?:\s|$)',block,re.M)
        if boundary:
            block=block[:boundary.start()]
        block=re.sub(r'\n/\*.*?\*/\s*$', '\n', block, flags=re.S)
        yield start.group(2),start.group(3),block.rstrip()+'\n'


def generated():
    texts={m:(LEAN/'GhostMemory'/f'{m}.lean').read_text() for m in MODULES}
    found={}
    defs=[]
    for module,text in texts.items():
        for kind,name,block in declarations(text):
            if kind=='theorem' and name not in MODEL_LEMMAS:
                found[name]=block
            elif name not in OMIT_DEFS:
                defs.append(block)
    missing=set(TARGETS)-set(found)
    assert not missing, missing
    headers={name:found[name].split(':=',1)[0].rstrip() for name in TARGETS}
    challenge='''import Mathlib

/-! Independent target specification for the explicit ghost-transparent model.
The holes below are intentional Palomar challenge holes. They are not proofs.
No local proof library or Solution is imported. -/
namespace GhostMemory
open scoped BigOperators
noncomputable section

'''+ '\n'.join(defs)+'\n\n'+ '\n\n'.join(headers[n]+' := by\n  sorry' for n in TARGETS)+ '\n\nend\nend GhostMemory\n'
    # Replay each library body verbatim, including proof code and declarations.
    bodies=[]
    for module,text in texts.items():
        body=re.sub(r'^import [^\n]+\n','',text,flags=re.M)
        bodies.append('-- BEGIN SOURCE '+module+'\n'+body+'\n-- END SOURCE '+module+'\n')
    solution='import Mathlib\n\n/-! Full independent proof-source replay. Uncompiled research draft. -/\n\n'+'\n'.join(bodies)
    comparator={
        'challenge_module':'GhostMemory.Challenge',
        'solution_module':'GhostMemory.Solution',
        'theorem_names':['GhostMemory.'+n for n in TARGETS],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True,
    }
    audit='import GhostMemory.Main\nimport GhostMemory.Ordinary\nimport GhostMemory.Merge\n\n'+ '\n'.join('#print axioms GhostMemory.'+n for n in TARGETS)+'\n'
    return {'palomar/GhostMemory/Challenge.lean':challenge,
            'palomar/GhostMemory/Solution.lean':solution,
            'palomar/GhostMemory/comparator.json':json.dumps(comparator,indent=2)+'\n',
            'scripts/Audit.lean':audit}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    for path,text in generated().items():
        target=LEAN/path
        if args.check:
            assert target.read_text()==text, 'stale: '+path
        else:
            target.parent.mkdir(parents=True,exist_ok=True);target.write_text(text)
    print(('verified' if args.check else 'generated')+f' {len(TARGETS)} synchronized independent targets')

if __name__=='__main__':main()
