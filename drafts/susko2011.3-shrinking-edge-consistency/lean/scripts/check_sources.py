#!/usr/bin/env python3
"""Check source correspondence and draft hygiene without invoking Lean."""
from pathlib import Path
import hashlib
import json
import re
from sync_challenge import ROOT, LIB, PAL, headers, shared_definitions

targets = json.loads((ROOT / 'checks/targets.json').read_text())
canonical = headers('\n'.join(p.read_text() for p in sorted(LIB.glob('*.lean'))))
challenge = (PAL / 'Challenge.lean').read_text()
solution = (PAL / 'Solution.lean').read_text()
for label, text in [('Challenge', challenge), ('Solution', solution)]:
    actual = headers(text)
    assert set(actual) == set(targets), (label, set(actual) ^ set(targets))
    for name in targets:
        assert actual[name] == canonical[name], (label, name)
shared = shared_definitions()
assert challenge.startswith(shared)
assert 'import ShrinkingEdge.' not in challenge
assert len(re.findall(r'\bsorry\b', challenge)) == len(targets)
for path in list(LIB.glob('*.lean')) + [PAL / 'Solution.lean']:
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', path.read_text()), path
config = json.loads((PAL / 'comparator.json').read_text())
assert config['theorem_names'] == ['ShrinkingEdgeChallenge.' + t for t in targets]
assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
assert config['enable_nanoda'] is True
manifest = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
assert next(p for p in manifest['packages'] if p['name'] == 'mathlib')['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(json.dumps({'status': 'passed', 'matching_targets': len(targets),
                  'shared_definitions_sha256': hashlib.sha256(shared.encode()).hexdigest(),
                  'proof_holes_in_library_or_solution': 0,
                  'compilation_performed': False}, indent=2))
