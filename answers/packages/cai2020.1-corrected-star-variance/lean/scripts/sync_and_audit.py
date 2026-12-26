#!/usr/bin/env python3
"""Synchronize independent Palomar files and audit source fidelity; never runs Lean."""
from pathlib import Path
import argparse
import hashlib
import json
import re

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
MODULES = ('Defs', 'Moments', 'Main', 'TwoDemeDefs', 'TwoDeme', 'SeriesDefs', 'Series')
PROOF_MODULES = ('Moments', 'Main', 'TwoDeme', 'Series')
NAMESPACE = 'StarVarianceChallenge'


def body(name):
    text = (LEAN / 'StarVariance' / f'{name}.lean').read_text()
    text = re.sub(r'^import .*\n', '', text, flags=re.M)
    text = text.replace('namespace StarVariance\n', '').replace('end StarVariance\n', '')
    return text.strip() + '\n'


def targets():
    out = []
    for module in PROOF_MODULES:
        text = body(module)
        for match in re.finditer(r'^theorem (\w+)\b', text, re.M):
            end = text.index(':=', match.end())
            out.append((module, match.group(1), text[match.start():end].rstrip()))
    return out


def moments_definitions():
    text = body('Moments')
    first = re.search(r'^theorem ', text, re.M)
    prefix = text[:first.start()]
    assert 'def expect ' in prefix
    assert not re.search(r'^(private )?(theorem|lemma) ', prefix, re.M)
    return prefix


def proof_body(name):
    text = body(name)
    if name == 'Moments':
        return text[len(moments_definitions()):]
    return text


def expected():
    header = (
        'import Mathlib\n\n'
        '/-! Independent Palomar environment for the star-variance model. -/\n'
        f'namespace {NAMESPACE}\n\n'
    )
    footer = f'\nend {NAMESPACE}\n'
    defs = ('-- BEGIN SHARED DEFINITIONS\n' + body('Defs') + moments_definitions() +
            body('TwoDemeDefs') + body('SeriesDefs') + '-- END SHARED DEFINITIONS\n\n')
    challenge = header + defs + '\n\n'.join(sig + ' := by\n  sorry' for _, _, sig in targets()) + footer
    solution = header + defs + '\n'.join(proof_body(m) for m in PROOF_MODULES) + footer
    config = {
        'challenge_module': 'StarVariance.Challenge',
        'solution_module': 'StarVariance.Solution',
        'theorem_names': [f'{NAMESPACE}.{name}' for _, name, _ in targets()],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    lib_audit = 'import StarVariance.TwoDeme\nimport StarVariance.Series\n\n' + ''.join(
        f'#print axioms StarVariance.{name}\n' for _, name, _ in targets())
    solution_audit = 'import StarVariance.Solution\n\n' + ''.join(
        f'#print axioms {NAMESPACE}.{name}\n' for _, name, _ in targets())
    return {
        'palomar/StarVariance/Challenge.lean': challenge,
        'palomar/StarVariance/Solution.lean': solution,
        'palomar/StarVariance/comparator.json': json.dumps(config, indent=2) + '\n',
        'scripts/Audit.lean': lib_audit,
        'scripts/AuditSolution.lean': solution_audit,
    }


def remove_comments(text):
    # These project sources have no nested block comments or string literals containing comments.
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', text, flags=re.S))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate files before checking')
    parser.add_argument('--schema', type=Path, help='official formalization.yaml v0.4 JSON schema')
    args = parser.parse_args()
    files = expected()
    if args.write:
        for relative, text in files.items():
            path = LEAN / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    for relative, text in files.items():
        assert (LEAN / relative).read_text() == text, f'out of sync: {relative}'
    assert len(targets()) == len({name for _, name, _ in targets()})
    admission = re.compile(r'\b(sorry|admit|axiom|unsafe)\b')
    for path in LEAN.rglob('*.lean'):
        if '.lake' in path.relative_to(LEAN).parts or path.name == 'Challenge.lean':
            continue
        assert not admission.search(remove_comments(path.read_text())), f'admission in {path}'
    challenge = remove_comments(files['palomar/StarVariance/Challenge.lean'])
    assert len(re.findall(r'\bsorry\b', challenge)) == len(targets())
    assert not re.search(r'^import StarVariance', challenge, re.M)
    solution = remove_comments(files['palomar/StarVariance/Solution.lean'])
    assert not re.search(r'^import StarVariance', solution, re.M)
    schema_status = 'not requested'
    if args.schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((LEAN / 'palomar/StarVariance/formalization.yaml').read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        schema_status = 'passed'
    report = {
        'status': 'passed',
        'public_theorem_targets': len(targets()),
        'challenge_placeholders': len(targets()),
        'proof_source_admissions': 0,
        'independent_solution': True,
        'definitions_byte_matched': True,
        'theorem_statements_byte_matched': True,
        'solution_proofs_byte_matched': True,
        'metadata_schema': schema_status,
        'scope': 'source synchronization',
        'source_sha256': {m: hashlib.sha256((LEAN / 'StarVariance' / f'{m}.lean').read_bytes()).hexdigest()
                          for m in MODULES},
    }
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
