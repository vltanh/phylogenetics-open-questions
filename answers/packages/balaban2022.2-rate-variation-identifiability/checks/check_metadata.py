#!/usr/bin/env python3
"""Validate submission metadata and exact target coverage; no Lean execution."""
import json
from pathlib import Path
import re

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
META = LEAN / 'palomar/RateVariation'


def main():
    metadata = yaml.safe_load((META / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    targets = json.loads((LEAN / 'targets.json').read_text())
    mapping = json.loads((LEAN / 'claim_map.json').read_text())
    assert len(targets) == len(set(targets)) == 43
    assert sorted(sum(mapping.values(), [])) == sorted(targets)
    assert len(mapping) == 8
    config = json.loads((META / 'comparator.json').read_text())
    expected = {'RateVariationChallenge.' + name for name in targets}
    assert set(config['theorem_names']) == expected
    assert {item['lean'] for item in metadata['alignment']['statements']} == expected
    assert set(item['source'] for item in metadata['alignment']['statements']) == set(mapping)
    assert metadata['status']['sorry_count'] == metadata['status']['sorry_in_definitions'] == 0
    assert set(metadata['status']['axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
    assert (META / 'Challenge.lean').read_text().count('  sorry\n') == len(targets)
    manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    paper = (ROOT / 'docs/paper.tex').read_text()
    assert len(re.findall(r'\\begin\{(?:theorem|lemma|proposition)\}', paper)) == 8
    result = {'status': 'passed', 'schema': 'official formalization.yaml v0.4',
              'numbered_paper_claims': 8, 'matched_targets': len(targets),
              'definition_sync': 'run lean/scripts/sync_targets.py',
              'kernel_verification_record': metadata['alignment']['verification'],
              'axiom_record': metadata['status']['axioms']}
    (ROOT / 'checks/metadata_results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
