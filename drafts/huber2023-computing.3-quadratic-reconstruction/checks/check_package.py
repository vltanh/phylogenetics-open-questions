#!/usr/bin/env python3
"""Static source/package verification, explicitly excluding Lean execution."""
from pathlib import Path
import argparse
import importlib.util
import json
import re

root = Path(__file__).resolve().parents[1]
lean = root / 'lean'
pal = lean / 'palomar/QuadraticConsensus'


def code_only(text):
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def headers(text):
    return [(name, ' '.join(body.split())) for name, body in
        re.findall(r'^theorem\s+(\w+)\b(.*?)\s*:=\s*by', text, re.M | re.S)]


def check(write=False):
    ch = (pal / 'Challenge.lean').read_text()
    sol = (pal / 'Solution.lean').read_text()
    assert re.findall(r'^import (.+)$', ch, re.M) == ['Mathlib']
    assert re.findall(r'^import (.+)$', sol, re.M) == ['QuadraticConsensus.Main']
    assert headers(ch) == headers(sol)
    config = json.loads((pal / 'comparator.json').read_text())
    expected = ['QuadraticConsensusChallenge.'+name for name, _ in headers(ch)]
    assert config['theorem_names'] == expected and len(expected) == 12
    assert len(re.findall(r'\bsorry\b', code_only(ch))) == 12
    count = 0
    for file in lean.rglob('*.lean'):
        if '.lake' in file.parts or file.name == 'Challenge.lean':
            continue
        text = code_only(file.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), str(file)
        assert 'import QuadraticConsensus.Challenge' not in text
        count += len(re.findall(r'^theorem\s+', text, re.M))
    path = lean / 'scripts/sync_challenge_defs.py'
    spec = importlib.util.spec_from_file_location('sync_defs', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    actual = ch.split(module.begin, 1)[1].split(module.end, 1)[0]
    assert actual == module.shared_definitions()
    schema_status = 'not run: install PyYAML and jsonschema to validate'
    try:
        import yaml
        import jsonschema
    except ImportError:
        pass
    else:
        metadata = yaml.safe_load((pal / 'formalization.yaml').read_text())
        schema = json.loads((root / 'checks/formalization-v0.4.schema.json').read_text())
        jsonschema.validate(metadata, schema)
        schema_status = 'passed official v0.4 schema'
    report = dict(challenge_target_count=len(expected), library_and_solution_theorems=count,
        identical_challenge_solution_headers=True, identical_shared_definitions=True,
        standalone_challenge=True, proof_admissions_outside_challenge=0,
        custom_axioms=0, metadata_schema=schema_status,
        lean_elaboration='not run', lean_kernel_check='not run', comparator='not run', nanoda='not run')
    print(json.dumps(report, indent=2))
    if write:
        (root / 'checks/package_results.json').write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    check(parser.parse_args().write)
