#!/usr/bin/env python3
"""Static consistency audit. This does not run Lean or establish elaboration."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def shared(text):
    start, end = '-- BEGIN SHARED DEFINITIONS', '-- END SHARED DEFINITIONS'
    assert text.count(start) == text.count(end) == 1
    return text[text.index(start):text.index(end)+len(end)]


def signatures(text):
    return {m.group(1): ' '.join(m.group(0).split())
            for m in re.finditer(r'^theorem\s+(\w+)\b[\s\S]*?(?=\s*:=)', text, re.M)}


def strip_comments(text):
    # Lean block comments may nest.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            i = text.find('\n', i)
            if i == -1:
                break
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'unclosed comment'
    return ''.join(out)


def audit(schema=None):
    lean = ROOT/'lean'
    defs = (lean/'ExactTopology/Defs.lean').read_text()
    library = (lean/'ExactTopology/Main.lean').read_text()
    challenge = (lean/'palomar/ExactTopology/Challenge.lean').read_text()
    solution = (lean/'palomar/ExactTopology/Solution.lean').read_text()
    assert shared(defs) == shared(challenge)
    lib_sigs, chal_sigs, sol_sigs = map(signatures, (library, challenge, solution))
    assert chal_sigs == sol_sigs
    assert all(lib_sigs[k] == sig for k, sig in chal_sigs.items())
    config = json.loads((lean/'palomar/ExactTopology/comparator.json').read_text())
    assert config['theorem_names'] == ['ExactTopologyChallenge.'+k for k in chal_sigs]
    assert not re.search(r'(?:public\s+)?import\s+ExactTopology', challenge)
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == len(chal_sigs)
    for path in [lean/'ExactTopology/Defs.lean', lean/'ExactTopology/Main.lean',
                 lean/'palomar/ExactTopology/Solution.lean']:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', strip_comments(path.read_text())), path
    if schema:
        import yaml
        import jsonschema
        data = yaml.safe_load((lean/'palomar/ExactTopology/formalization.yaml').read_text())
        jsonschema.validate(data, json.loads(Path(schema).read_text()))
    print(json.dumps({'independent_targets': len(chal_sigs), 'definitions_identical': True,
                      'signatures_identical': True, 'implementation_holes': 0,
                      'metadata_schema_checked': bool(schema),
                      'lean_compiled': False, 'comparator_run': False}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--schema')
    args = parser.parse_args()
    audit(args.schema)
