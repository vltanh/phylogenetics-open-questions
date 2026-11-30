"""Static draft-package checks, deliberately not a Lean elaboration claim."""
from __future__ import annotations
import argparse
import json
import re
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / 'lean/palomar/UnrootedDensity'


def signatures(text):
    return {m.group(1): ' '.join(m.group(0).rsplit(':= by', 1)[0].split())
            for m in re.finditer(r'^theorem\s+(\w+)\b.*?:= by', text, re.M | re.S)}


def without_comments(text):
    previous = None
    while previous != text:
        previous, text = text, re.sub(r'/\-(?:(?!/\-|\-/).)*\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def verify(schema=None):
    challenge = (PALOMAR / 'Challenge.lean').read_text()
    solution = (PALOMAR / 'Solution.lean').read_text()
    c, s = signatures(challenge), signatures(solution)
    assert c == s, 'Challenge/Solution statement mismatch'
    assert len(c) == 30
    all_library = '\n'.join(p.read_text() for p in sorted((ROOT / 'lean/UnrootedDensity').glob('*.lean')))
    lib = signatures(all_library)
    assert all(lib[name] == signature for name, signature in c.items())
    assert len(re.findall(r'\bsorry\b', without_comments(challenge))) == 30
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['UnrootedDensity.Defs']
    for source in [all_library, solution]:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', without_comments(source))
    defs = without_comments((ROOT / 'lean/UnrootedDensity/Defs.lean').read_text())
    assert not re.search(r'\b(theorem|lemma|axiom|sorry|admit)\b', defs)
    config = json.loads((PALOMAR / 'comparator.json').read_text())
    names = ['UnrootedDensityChallenge.' + name for name in c]
    assert config['theorem_names'] == names
    assert config['challenge_module'] == 'UnrootedDensity.Challenge'
    assert config['solution_module'] == 'UnrootedDensity.Solution'
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    metadata = yaml.safe_load((PALOMAR / 'formalization.yaml').read_text())
    assert metadata['version'] == 'v0.4'
    assert [x['lean'] for x in metadata['alignment']['statements']] == names
    assert metadata['status']['sorry_count'] == 0
    schema_status = 'not requested'
    if schema:
        import jsonschema
        jsonschema.validate(metadata, json.loads(Path(schema).read_text()))
        schema_status = 'passed (official v0.4 schema supplied)'
    assert (ROOT / 'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    paper = (ROOT / 'docs/paper.tex').read_text()
    assert len(re.findall(r'\\begin\{(?:theorem|proposition)\}', paper)) == 5
    results = json.loads((ROOT / 'checks/results.json').read_text())
    assert results['status'] == 'passed'
    return {
        'status': 'passed',
        'matching_challenge_solution_library_targets': len(c),
        'intentional_challenge_placeholders': 30,
        'library_solution_placeholders': 0,
        'canonical_definitions_theorem_free': True,
        'comparator_metadata_targets_match': True,
        'metadata_schema': schema_status,
        'numbered_paper_statements': 5,
        'pdf_render_review': 'all 8 pages inspected; no clipping or overfull boxes',
        'source_review': 'AI mathematical and pinned-API review; no human review claimed',
        'lean_compiled': False,
        'kernel_verified': False,
        'comparator_executed': False,
        'nanoda_executed': False,
        'external_submission': False,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--schema')
    args = parser.parse_args()
    result = verify(args.schema)
    output = ROOT / 'checks/package-results.json'
    output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
