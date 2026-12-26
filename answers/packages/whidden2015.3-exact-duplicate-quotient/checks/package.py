#!/usr/bin/env python3
"""Synchronize independent Palomar targets and build/check a deterministic archive.

This performs source/metadata checks only. It never invokes Lean or Comparator.
"""
from pathlib import Path
import argparse
import hashlib
import io
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
NAME = 'DuplicateQuotient'
PAL = LEAN / 'palomar' / NAME
MODULES = ['Charts', 'Moves', 'Clades', 'Obstruction', 'Exponential', 'Main']


def explicit_args(header):
    tail = header.split(None, 2)[2].lstrip()
    args = []
    while tail and tail[0] in '({[':
        opener = tail[0]
        closer = {'(': ')', '{': '}', '[': ']'}[opener]
        depth = 0
        for index, char in enumerate(tail):
            if char == opener:
                depth += 1
            elif char == closer:
                depth -= 1
                if depth == 0:
                    break
        assert depth == 0, header
        binder = tail[1:index]
        if opener == '(':
            args.extend(binder.split(':', 1)[0].split())
        tail = tail[index + 1:].lstrip()
    assert tail.startswith(':'), header
    return args


def declarations():
    result = []
    for module in MODULES:
        text = (LEAN / NAME / (module + '.lean')).read_text()
        for match in re.finditer(r'^theorem\s+(\w+)\b([\s\S]*?)(?: := by\n| :=\n)', text, re.M):
            name = match.group(1)
            header = 'theorem ' + name + match.group(2)
            result.append((name, header, explicit_args(header), module))
    assert len({x[0] for x in result}) == len(result)
    return result


def generated_targets():
    defs = (LEAN / NAME / 'Defs.lean').read_text()
    context = ('\nnamespace DuplicateQuotientChallenge\n'
               'open DuplicateQuotient MeasureTheory\nopen scoped BigOperators ENNReal\n\n')
    challenge = defs + context
    solution = ('module\npublic import DuplicateQuotient.Main\n'
                '@[expose] public section\n' + context)
    names = []
    for name, header, args, module in declarations():
        if name == 'profile_choice_card':
            challenge += 'open scoped Classical\n\n'
            solution += 'open scoped Classical\n\n'
        names.append(NAME + 'Challenge.' + name)
        challenge += header + ' := by\n  sorry\n\n'
        solution += header + ' := by\n  exact ' + NAME + '.' + name + ' ' + ' '.join(args) + '\n\n'
    challenge += 'end DuplicateQuotientChallenge\n'
    solution += 'end DuplicateQuotientChallenge\n'
    comparator = dict(challenge_module=NAME + '.Challenge', solution_module=NAME + '.Solution',
                      theorem_names=names, definition_names=[],
                      permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    audit = 'module\npublic import DuplicateQuotient.Main\n\n'
    audit += '\n'.join('#print axioms ' + NAME + '.' + x[0] for x in declarations()) + '\n'
    return {PAL / 'Challenge.lean': challenge.encode(), PAL / 'Solution.lean': solution.encode(),
            PAL / 'comparator.json': (json.dumps(comparator, indent=2) + '\n').encode(),
            LEAN / 'scripts' / 'Audit.lean': audit.encode()}


def files():
    for path in sorted(ROOT.rglob('*')):
        rel = path.relative_to(ROOT)
        if not path.is_file() or any(p.startswith('.') or p == '__pycache__' for p in rel.parts):
            continue
        if path.name in ('submission.zip', 'submission.sha256', 'MANIFEST.sha256'):
            continue
        if path.suffix in ('.pyc', '.log', '.aux', '.out'):
            continue
        yield path, rel.as_posix()


def archive_bytes(paths, manifest):
    output = io.BytesIO()
    with zipfile.ZipFile(output, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        items = [(rel, path.read_bytes()) for path, rel in paths] + [('MANIFEST.sha256', manifest)]
        for rel, data in items:
            info = zipfile.ZipInfo(ROOT.name + '/' + rel, (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data)
    return output.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, expected in generated_targets().items():
        if args.check:
            assert path.read_bytes() == expected, f'Unsynchronized target: {path}'
        else:
            path.write_bytes(expected)
    for path in LEAN.rglob('*.lean'):
        if path.name == 'Challenge.lean':
            continue
        code = re.sub(r'/\-[\s\S]*?\-/', '', path.read_text())
        code = re.sub(r'--[^\n]*', '', code)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', code), path
    import yaml
    import jsonschema
    metadata = yaml.safe_load((PAL / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert metadata['status']['sorry_count'] == 0
    assert metadata['review']['status'] == 'agent-reviewed'
    assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    assert (ROOT / 'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    checks = json.loads((ROOT / 'checks/results.json').read_text())
    assert checks['large_input']['leaves'] == 10000
    paths = list(files())
    manifest = ''.join(hashlib.sha256(path.read_bytes()).hexdigest() + '  ' + rel + '\n'
                       for path, rel in paths).encode()
    archive = archive_bytes(paths, manifest)
    digest = hashlib.sha256(archive).hexdigest()
    for path, expected in {ROOT / 'MANIFEST.sha256': manifest, ROOT / 'submission.zip': archive,
                           ROOT / 'submission.sha256': (digest + '  submission.zip\n').encode()}.items():
        if args.check:
            assert path.read_bytes() == expected, f'Stale archive/manifest: {path}'
        else:
            path.write_bytes(expected)
    print(json.dumps(dict(status='PASS', theorem_targets=len(declarations()), archive_files=len(paths)+1, sha256=digest), indent=2))


if __name__ == '__main__':
    main()
