#!/usr/bin/env python3
"""Static integrity check, intentionally not Lean compilation."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from sync_challenge import ROOT, TARGETS, generated


def main():
    root = ROOT.parent
    for name, content in generated().items():
        assert (ROOT/name).read_text() == content, f'Generated file differs: {name}'
    proof_files = []
    for p in ROOT.rglob('*.lean'):
        if p.name == 'Challenge.lean':
            continue
        src = re.sub(r'/\-[\s\S]*?\-/', '', p.read_text())
        src = re.sub(r'--[^\n]*', '', src)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', src), p
        assert not re.search(r'^\s*import .*Challenge', src, re.M), p
        proof_files.append(str(p.relative_to(root)))
    challenge=(ROOT/'palomar/EpisodeMaps/Challenge.lean').read_text()
    assert len(re.findall(r'^  sorry$',challenge,re.M))==len(TARGETS)
    assert re.findall(r'^import (.*)$',challenge,re.M)==['Mathlib']
    cfg=json.loads((ROOT/'palomar/EpisodeMaps/comparator.json').read_text())
    assert cfg['theorem_names']==['EpisodeMapsChallenge.'+t[1] for t in TARGETS]
    assert cfg['definition_names']==[]
    metadata=(ROOT/'palomar/EpisodeMaps/formalization.yaml').read_text()
    assert all('EpisodeMapsChallenge.'+t[1] in metadata for t in TARGETS)
    required=['docs/paper.tex','docs/paper.pdf','checks/solve.py','checks/verify.py',
              'checks/verification.json','README.md','SUBMISSION.md','LICENSE',
              'lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']
    assert all((root/p).is_file() for p in required)
    receipt={'status':'pass','kind':'static source/package checks only',
             'targets':len(TARGETS),'exact_signatures':True,
             'challenge_definitions_verbatim':True,'challenge_imports':['Mathlib'],
             'challenge_placeholders':len(TARGETS),'proof_admissions':0,
             'proof_files_checked':proof_files,
             'lean_compilation':False,'kernel_axiom_audit':False,
             'comparator':False,'nanoda':False,'palomar_submission':False,
             'mathematical_scope':'Order normalization and explicitly oracle-relative search; published optimizer and concrete tree lattice remain paper-level application.'}
    (root/'checks/package_verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k!='proof_files_checked'},indent=2))


if __name__=='__main__':
    main()
