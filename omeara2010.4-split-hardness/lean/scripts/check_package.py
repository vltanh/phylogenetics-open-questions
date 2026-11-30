#!/usr/bin/env python3
"""Static source/package checks only. This does not compile Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / 'palomar/SpeciesSplit'


def signatures(text):
    return {name: 'theorem ' + name + tail
            for name, tail in re.findall(r'^theorem (\w+)(.*?):= by', text, re.M | re.S)}


def shared(text):
    start = '-- BEGIN CANONICAL DEFINITIONS'
    stop = '-- END CANONICAL DEFINITIONS'
    assert text.count(start) == text.count(stop) == 1
    return text[text.index(start):text.index(stop) + len(stop)]


def main():
    defs = (ROOT / 'SpeciesSplit/Defs.lean').read_text()
    library = '\n'.join(p.read_text() for p in sorted((ROOT / 'SpeciesSplit').glob('*.lean'))
                        if p.name != 'Defs.lean')
    challenge = (PAL / 'Challenge.lean').read_text()
    solution = (PAL / 'Solution.lean').read_text()
    assert shared(defs) == shared(challenge), 'Canonical definitions differ'
    expected = signatures(library)
    assert expected == signatures(challenge) == signatures(solution), 'Theorem signatures differ'
    config = json.loads((PAL / 'comparator.json').read_text())
    assert config['theorem_names'] == ['SpeciesSplitChallenge.' + n for n in expected]
    assert len(re.findall(r'\bsorry\b', challenge)) == len(expected)
    for name, text in [('Defs', defs), ('Main', library), ('Solution', solution)]:
        assert not re.search(r'\b(sorry|admit|sorryAx)\b', text), (name, 'proof admission')
        assert not re.search(r'^\s*(axiom|unsafe)\s', text, re.M), (name, 'custom axiom/unsafe')
        assert 'import SpeciesSplit.Challenge' not in text
    print(f'Static checks: identical canonical definitions; {len(expected)} identical theorem signatures; no library/Solution admissions.')
    try:
        import yaml
        import jsonschema
    except ImportError:
        print('Metadata schema validation skipped: install PyYAML and jsonschema to run it.')
    else:
        schema = json.loads((PAL / 'formalization.schema.json').read_text())
        data = yaml.safe_load((PAL / 'formalization.yaml').read_text())
        jsonschema.validate(data, schema)
        print('Metadata validates against the bundled official v0.4 schema.')
    print('Lean was not compiled. Comparator and transitive axiom audit were not executed.')


if __name__ == '__main__':
    main()
