#!/usr/bin/env python3
"""Static source correspondence and official-schema audit; never compiles Lean."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

import jsonschema
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sync_challenge import LEAN, PAL, TREE_MODULES, commands, definition_blocks, mask_comments, render, theorem_info


def main():
    targets = json.loads((LEAN / 'scripts/targets.json').read_text())
    modules = {'IndelMoments.'+f.stem for f in (LEAN/'IndelMoments').glob('*.lean')} | {'IndelMoments.Solution'}
    imports = re.findall(r'^import all (\S+)$', (LEAN/'scripts/Audit.lean').read_text(), re.M)
    assert len(imports)==len(modules) and set(imports)==modules, 'Exhaustive audit must explicitly import all every library module and Solution'
    expected, axiom_script = render()
    for name, text in expected.items():
        assert (PAL / name).read_text() == text, f'{name} differs from generated source'
    assert (LEAN / 'scripts/Audit.lean').read_text() == axiom_script
    challenge = expected['Challenge.lean']
    solution = expected['Solution.lean']
    assert re.findall(r'^(?:public )?import (.+)$', challenge, re.M) == ['Mathlib']
    definitions = definition_blocks()
    definition_count = 0
    source_names = set()
    for source in (LEAN / 'IndelMoments').glob('*.lean'):
        source_names.update(re.findall(r'^theorem ([^\s({:]+)', mask_comments(source.read_text()), re.M))
    for module, text in definitions:
        start, end = f'-- BEGIN SHARED DEFINITIONS {module}\n', f'\n-- END SHARED DEFINITIONS {module}'
        assert challenge.split(start, 1)[1].split(end, 1)[0] == text
        code = mask_comments(text)
        assert not re.search(r'^(theorem|lemma)\b', code, re.M), module
        # A copied definition may contain proof terms for its own well-formedness,
        # but must not depend on a theorem proved by this research library.
        for name in source_names:
            assert not re.search(r'(?<![\w])'+re.escape(name)+r'(?![\w])', code), (module, name)
        definition_count += len(re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive)\b', code, re.M))
    for path in sorted((LEAN / 'IndelMoments').glob('*.lean')) + [PAL / 'Solution.lean']:
        code = mask_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', code), path
    code = mask_comments(challenge)
    assert len(re.findall(r'^theorem ', code, re.M)) == len(targets)
    assert len(re.findall(r'^  sorry$', code, re.M)) == len(targets)
    # The generated target bodies are all exactly the placeholder; none is
    # solved by a copied library proof or by importing the solution.
    assert len(re.findall(r':= by\n  sorry\n', code)) == len(targets)
    config = json.loads(expected['comparator.json'])
    assert config['theorem_names'] == ['IndelMomentsChallenge.'+t['name'] for t in targets]
    legacy = [t for t in targets if not t['module'].startswith('Tree')]
    assert len(legacy) == 39
    metadata = yaml.safe_load((PAL / 'formalization.yaml').read_text())
    schema_path = PAL / 'formalization-v0.4.schema.json'
    jsonschema.validate(metadata, json.loads(schema_path.read_text()))
    assert [x['lean'] for x in metadata['alignment']['statements']] == config['theorem_names']
    coverage = []
    for target in targets:
        info = theorem_info(target['module'], target['name'])
        coverage.append({'paper': target['paper'], 'source_module':'IndelMoments.'+target['module'],
                         'source_declaration':info['qualified'],
                         'challenge_declaration':'IndelMomentsChallenge.'+target['name'],
                         'header_sha256':sha256(info['signature'].encode()).hexdigest(),
                         'status':'source-aligned; current build/kernel evidence is recorded separately'})
    result = {'result':'PASS', 'target_signatures':len(targets), 'preserved_legacy_targets':39,
              'copied_definition_commands':definition_count, 'definition_blocks':len(definitions),
              'definitions':'byte-identical source commands', 'challenge_imports':['Mathlib'],
              'challenge_targets':'all intentional placeholders; no copied theorem proofs',
              'library_theorem_dependencies_in_definitions':0,
              'solution_admissions':0, 'new_axiom_declarations':0,
              'formalization_schema':'official v0.4: PASS',
              'formalization_schema_sha256':sha256(schema_path.read_bytes()).hexdigest(),
              'verification_evidence':'checks/build-repair-verification.json', 'static_audit_only':True}
    (LEAN.parent / 'checks/palomar-audit.json').write_text(json.dumps(result,indent=2)+'\n')
    (LEAN.parent / 'checks/formal-coverage.json').write_text(json.dumps(coverage,indent=2)+'\n')
    print(json.dumps(result, indent=2))
    return result


if __name__ == '__main__':
    main()
