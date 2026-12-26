#!/usr/bin/env python3
"""Source-level admission, interface, pinning and metadata checks."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
PACKAGE=ROOT.parent


def main():
    subprocess.run([sys.executable,str(ROOT/'scripts/sync_challenge.py'),'--check'],check=True)
    paths=list((ROOT/'HoldoutCalibration').glob('*.lean'))+[ROOT/'palomar/HoldoutCalibration/Solution.lean']
    for path in paths:
        text=path.read_text()
        # Files do not contain nested comments; remove comments before scanning.
        source=re.sub(r'/\-.*?\-/','',text,flags=re.S)
        source=re.sub(r'--[^\n]*','',source)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',source),path
    challenge=(ROOT/'palomar/HoldoutCalibration/Challenge.lean').read_text()
    assert challenge.startswith('import Mathlib\n')
    assert 'import HoldoutCalibration.' not in challenge
    comparator=json.loads((ROOT/'palomar/HoldoutCalibration/comparator.json').read_text())
    assert len(comparator['theorem_names'])==len(re.findall(r'^  sorry$',challenge,re.M))
    assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((ROOT/'lake-manifest.json').read_text())
    assert manifest['name']=='HoldoutCalibration'
    assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    result={'targets':len(comparator['theorem_names']), 'definitions_and_signatures':'synchronized',
            'solution_source_admissions':0,'custom_source_axioms':0,'lean_compiled':False,
            'comparator_run':False,'nanoda_run':False,
            'source_sha256':{str(p.relative_to(PACKAGE)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}
    (PACKAGE/'checks/static-audit.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':main()
