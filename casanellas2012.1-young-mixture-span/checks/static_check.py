#!/usr/bin/env python3
"""Check source hygiene, independent targets and metadata without running Lean."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def strip_comments(text):
    """Lean's nested block comments and line comments; no source strings are needed here."""
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            if not depth:
                out.append(text[i])
            elif text[i] == '\n':
                out.append('\n')
            i += 1
    assert depth == 0, 'Unclosed Lean comment'
    return ''.join(out)


def main():
    spec = importlib.util.spec_from_file_location('sync_palomar', ROOT / 'lean/scripts/sync_palomar.py')
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    # Regression: theorem bodies must not be confused with named arguments.
    sample = 'theorem probe (x : Fin (n := 3)) : f (K := ℝ) x = x := by rfl'
    assert sync.extract_signature(sample, 'probe') == ' (x : Fin (n := 3)) : f (K := ℝ) x = x'
    for path, expected in sync.generated().items():
        assert path.read_text() == expected, f'Generated-file drift: {path}'
    palomar = ROOT / 'lean/palomar/YoungMixtures'
    challenge = strip_comments((palomar / 'Challenge.lean').read_text())
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
    holes = len(re.findall(r'\bsorry\b', challenge))
    assert holes == len(sync.TARGETS)
    solution_text = (palomar / 'Solution.lean').read_text()
    for module, original, target, args, context in sync.TARGETS:
        expected = sync.header(module, original, target, context)[len('theorem '+target):]
        assert sync.extract_signature(challenge, target) == expected
        assert sync.extract_signature(solution_text, target) == expected
    assert 'Pattern (I := I) color' in sync.extract_signature(solution_text, 'flag_realized')
    assert 'Module.finrank K (mixtureSpan (I := Fin 3)' in sync.extract_signature(
        solution_text, 'johnson_mixture_dimension')
    assert not re.search(r'\b(?:admit|axiom|unsafe|native_decide)\b', challenge)
    proof_files = sorted((ROOT / 'lean/YoungMixtures').glob('*.lean'))
    proof_files += [palomar / 'Solution.lean']
    theorem_count = 0
    for path in proof_files:
        code = strip_comments(path.read_text())
        assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', code), path
        assert not re.search(r'^import .*Challenge', code, re.M), path
        theorem_count += len(re.findall(r'^(?:theorem|lemma) ', code, re.M))
    config = json.loads((palomar / 'comparator.json').read_text())
    assert config['theorem_names'] == ['YoungMixturesChallenge.' + t[2] for t in sync.TARGETS]
    metadata = yaml.safe_load((palomar / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert metadata['status']['sorry_count'] == 0
    for key in ('compiled', 'kernel_verified', 'comparator_run', 'nanoda_run'):
        assert metadata['status'][key] is False
    assert 'axioms' not in metadata['status']
    assert [r['declaration'] for r in metadata['status']['main_results']] == [
        'YoungMixtures.' + t[1] for t in sync.TARGETS]
    manifest = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
    mathlib = next(x for x in manifest['packages'] if x['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    pdf = (ROOT / 'docs/paper.pdf').read_bytes()
    assert pdf.startswith(b'%PDF-')
    pdf_hash = hashlib.sha256(pdf).hexdigest()
    assert pdf_hash == '673b508968b833d11c7e96d1f9e06998c9a51c5f320b90871b90ab947ddd84f3'
    results = json.loads((ROOT / 'checks/results.json').read_text())
    assert results['status'] == 'passed' and len(results['cases']) == 24
    assert results['counts'] == {'orbit_words': 1070, 'inversion_coordinates': 46680, 'tree_coordinates': 46680, 'boundary_models': 407, 'positive_models': 650, 'interpolation_coordinates': 3920}
    johnson = json.loads((ROOT / 'checks/johnson-results.json').read_text())
    assert johnson['status'] == 'passed'
    assert johnson['table_polynomials'] == 432 and johnson['inverse_product_entries'] == 225
    assert johnson['counts'] == {'orbit_words': 34588, 'binary_tree_coordinates': 144,
        'positive_models': 405, 'interpolation_coordinates': 1296}
    assert metadata['status']['question_status'] == 'Partial'
    assert all(r['claim_status'] == 'Claimed' for r in metadata['status']['main_results'])
    report = {'status': 'passed source checks; Lean not run',
        'proof_files_checked': len(proof_files), 'proof_and_wrapper_theorems': theorem_count,
        'challenge_targets': len(sync.TARGETS), 'intentional_challenge_holes': holes,
        'proof_admissions': 0, 'project_axiom_declarations': 0,
        'definitions_and_signatures': 'exact generated match',
        'formalization_schema': 'official self-contained v0.4; validated',
        'paper_pdf_sha256': pdf_hash, 'mathlib_revision': mathlib['rev'],
        'lean_elaboration': 'not run', 'kernel_verification': 'not run',
        'transitive_axiom_audit': 'not run', 'comparator': 'not run', 'nanoda': 'not run'}
    (ROOT / 'checks/static-results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
