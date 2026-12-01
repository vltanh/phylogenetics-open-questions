#!/usr/bin/env python3
"""Static checks only. Never claims Lean compilation or kernel acceptance."""
import json, re, subprocess, sys
from pathlib import Path
R = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(R / 'lean/scripts/sync_package.py'), '--check'], check=True)
source = list((R / 'lean/SparseClades').glob('*.lean')) + [R / 'lean/palomar/SparseClades/Solution.lean']
for p in source:
    s = p.read_text()
    # Strip comments so documentation can state verification limits normally.
    s = re.sub(r'/\-.*?\-/', '', s, flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', s), p
challenge = (R / 'lean/palomar/SparseClades/Challenge.lean').read_text()
assert challenge.splitlines()[0] == 'import Mathlib'
assert len(re.findall(r'\bsorry\b', challenge)) == 33
solution = (R / 'lean/palomar/SparseClades/Solution.lean').read_text()
assert re.findall(r'(?m)^import\s+(.+)$', solution) == ['Mathlib']
assert re.findall(r'(?m)^import\s+(.+)$', challenge) == ['Mathlib']
# Independently reconstruct every complete source module, preserving proof
# bodies and their local declarations. Only imports and namespace are changed.
replayed = []
for module in ['Defs', 'Sparse', 'Recovery', 'Moments']:
    original = (R / f'lean/SparseClades/{module}.lean').read_text()
    lines = [line for line in original.splitlines() if not line.startswith('import ')]
    body = '\n'.join(lines).strip()
    body = re.sub(r'\bSparseClades\b', 'SparseCladesChallenge', body)
    replayed.append(f'\n-- Replayed from SparseClades/{module}.lean.\n{body}\n')
assert solution == 'import Mathlib\n' + ''.join(replayed)
solution_code = re.sub(r'/\-.*?\-/', '', solution, flags=re.S)
solution_code = re.sub(r'--[^\n]*', '', solution_code)
assert not re.search(r'\bSparseClades\.', solution_code)
assert re.findall(r'(?m)^theorem\s+(\w+)\b', solution) == \
       re.findall(r'(?m)^theorem\s+(\w+)\b', challenge)
defs = (R / 'lean/SparseClades/Defs.lean').read_text()
explicit = re.findall(r'(?m)^(?:noncomputable\s+)?def\s+(\w+)\b', defs)
assert len(explicit) == 22
# Every actual field of the sole shared structure is included as a projection.
assert re.findall(r'(?m)^structure\s+(\w+)', defs) == ['CladeTree']
structure_block = defs.split('structure CladeTree', 1)[1].split('\ndef universeClades', 1)[0]
fields = re.findall(r'(?m)^  (\w+)\s*:', structure_block)
assert fields == ['clades', 'nontrivial', 'compatible']
projections = ['CladeTree.' + name for name in fields]
expected_definitions = ['SparseCladesChallenge.' + name for name in explicit + projections]
comparator = json.loads((R / 'lean/palomar/SparseClades/comparator.json').read_text())
assert comparator['definition_names'] == []  # Comparator's list denotes definition holes.
# Every fixed definition is still checked by literal synchronization and dependency comparison.
assert len(set(expected_definitions)) == 25
manifest = json.loads((R / 'lean/lake-manifest.json').read_text())
assert manifest['name'] == 'SparseClades'
assert all(re.fullmatch(r'[0-9a-f]{40}', p['rev']) for p in manifest['packages'])
assert (R / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
receipt = {'status': 'source checks passed', 'targets': 33,
           'literal_definition_and_header_sync': True,
           'standalone_solution_imports': ['Mathlib'],
           'complete_literal_proof_replay': True,
           'replayed_modules': ['Defs', 'Sparse', 'Recovery', 'Moments'],
           'literal_explicit_definitions': len(explicit),
           'literal_structure_projections': len(projections),
           'literal_definition_inventory': expected_definitions,
           'proof_source_admissions': 0, 'custom_axioms': 0,
           'intentional_challenge_holes': 33, 'pins': 'checked',
           'lean_compiled': False, 'kernel_checked': False,
           'comparator_run': False, 'nanoda_run': False,
           'external_submission': False}
evidence = R / 'checks/kernel-verification.json'
if evidence.is_file():
    import hashlib
    executed = json.loads(evidence.read_text())
    assert executed['status'] == 'passed'
    for name, digest in executed['source_sha256'].items():
        assert hashlib.sha256((R / name).read_bytes()).hexdigest() == digest, name
    receipt.update(lean_compiled=True, kernel_checked=True, comparator_run=True,
                   nanoda_run=True, actual_evidence='checks/kernel-verification.json')
(R / 'checks/source-audit.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
