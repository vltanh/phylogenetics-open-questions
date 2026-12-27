#!/usr/bin/env python3
"""Check source synchronization and proof admissions."""
from pathlib import Path
import json
import re
from sync_interfaces import ROOT, ARGS, headers


def main():
    target=ROOT/'palomar/LSHDependence'
    challenge=(target/'Challenge.lean').read_text();solution=(target/'Solution.lean').read_text()
    assert re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", challenge, re.M) == ["Mathlib"]
    def block(text):
        return text.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]
    assert block(challenge)==block((ROOT/'LSHDependence/Defs.lean').read_text())
    for name,header in headers().items():
        assert challenge.count(header+' := by')==1
        assert solution.count(header+' := by')==1
    for p in [*(ROOT/'LSHDependence').glob('*.lean'),target/'Solution.lean']:
        text=p.read_text()
        assert not re.search(r'\b(sorry|admit|sorryAx|unsafe|native_decide)\b|^\s*(axiom|constant)\b',text,re.M),p
    assert len(re.findall(r'\bsorry\b',challenge))==len(ARGS)
    config=json.loads((target/'comparator.json').read_text())
    assert config['theorem_names']==['LSHDependenceChallenge.'+n for n in ARGS]
    assert len(config['theorem_names'])==len(set(config['theorem_names']))
    assert config['definition_names']==[]  # all shared definitions are concrete, not holes
    assert set(config['permitted_axioms']) == {'propext','Classical.choice','Quot.sound'}
    assert config['enable_nanoda']
    print("Statement, definition and proof source checks passed")


if __name__ == "__main__":
    main()
