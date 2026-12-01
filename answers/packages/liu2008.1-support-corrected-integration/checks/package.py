#!/usr/bin/env python3
"""Audit source interfaces and create a deterministic Palomar submission archive.

This performs source checks, not Lean elaboration, kernel checking or Comparator.
Run from anywhere with a question-directory argument, or from an installed
question package without that argument. The optional --schema path
enables validation against the official formalization.yaml v0.4 JSON schema.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path

import yaml


def lean_code(source: str) -> str:
    """Remove nested Lean comments, retaining declaration layout and strings."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith('/-', i):
                depth += 1
                i += 2
            elif source.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if source[i] == '\n' else ' ')
                i += 1
        elif quoted:
            out.append(source[i])
            if source[i] == '\\' and i + 1 < len(source):
                out.append(source[i + 1])
                i += 2
                continue
            if source[i] == '"':
                quoted = False
            i += 1
        elif source.startswith('/-', i):
            depth = 1
            i += 2
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        else:
            if source[i] == '"':
                quoted = True
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError('Unterminated Lean block comment')
    return ''.join(out)


def theorem_headers(source: str) -> dict[str, str]:
    code = lean_code(source)
    result = {}
    for match in re.finditer(r'\btheorem\s+([\w\u0080-\uffff]+)', code):
        end = code.find(':=', match.end())
        if end < 0:
            raise ValueError(f'No proof separator for {match.group(1)}')
        result[match.group(1)] = ' '.join(code[match.end():end].split())
    return result


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def included(path: Path, root: Path) -> bool:
    rel = path.relative_to(root)
    if any(part in {'.lake', '.git', '__pycache__', 'rendered', 'tmp'} for part in rel.parts):
        return False
    if path.suffix in {'.pyc', '.aux', '.log', '.out', '.toc', '.synctex', '.fls', '.fdb_latexmk'}:
        return False
    return path.name not in {'submission.zip', 'submission.zip.sha256', 'SHA256SUMS'}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('question_directory', type=Path, nargs='?',
                        default=Path(__file__).resolve().parents[1])
    parser.add_argument('--schema', type=Path)
    parser.add_argument('--audit-only', action='store_true')
    args = parser.parse_args()
    root = args.question_directory.resolve()
    configs = list((root / 'lean/palomar').glob('*/comparator.json'))
    assert len(configs) == 1, configs
    config_path = configs[0]
    config = json.loads(config_path.read_text())
    challenge = config_path.parent / 'Challenge.lean'
    solution = config_path.parent / 'Solution.lean'
    ch = theorem_headers(challenge.read_text())
    so = theorem_headers(solution.read_text())
    names = [n.rsplit('.', 1)[-1] for n in config['theorem_names']]
    assert set(names) == set(ch) == set(so), (names, list(ch), list(so))
    for name in names:
        assert ch[name] == so[name], f'Statement mismatch: {name}'
    assert 'sorry' in lean_code(challenge.read_text()), 'Challenge should contain specification holes'
    bad = []
    for file in (root / 'lean').rglob('*.lean'):
        if file == challenge or '.lake' in file.parts:
            continue
        code = lean_code(file.read_text())
        if re.search(r'\b(sorry|admit|native_decide)\b|(?:^|\n)\s*(?:private\s+)?axiom\b', code):
            bad.append(str(file.relative_to(root)))
    assert not bad, f'Unresolved proof or custom axiom: {bad}'
    metadata_path = config_path.parent / 'formalization.yaml'
    metadata = yaml.safe_load(metadata_path.read_text())
    schema_result = 'not requested'
    schema_sha = None
    if args.schema:
        import jsonschema
        schema = json.loads(args.schema.read_text())
        validator = jsonschema.validators.validator_for(schema)
        validator.check_schema(schema)
        validator(schema).validate(metadata)
        schema_result = 'passed'
        schema_sha = digest(args.schema)
    required = ['README.md', 'docs/paper.tex', 'docs/paper.pdf', 'lean/lean-toolchain',
                'lean/lakefile.toml', 'lean/lake-manifest.json', 'checks/verify.py']
    for rel in required:
        assert (root / rel).is_file(), f'Missing {rel}'
    challenge_imports = re.findall(r'(?m)^\s*(?:public\s+)?import\s+([^\n]+)', challenge.read_text())
    assert all(i.strip().startswith('Mathlib') for i in challenge_imports), challenge_imports
    report = {
        'question_directory': root.name,
        'interface_targets': len(names),
        'challenge_solution_statement_text': 'matched',
        'proof_source_hole_and_custom_axiom_scan': 'passed',
        'formalization_schema': schema_result,
        'schema_sha256': schema_sha,
        'lean_elaboration': 'not run',
        'lean_kernel_audit': 'not run',
        'comparator': 'not run',
        'nanoda': 'not run',
        'palomar_submission': 'not submitted',
        'limitations': 'Textual interface checks and source review do not establish successful Lean elaboration.',
    }
    (root / 'checks/integration-report.json').write_text(json.dumps(report, indent=2) + '\n')
    if args.audit_only:
        print(json.dumps(report, indent=2))
        return
    files = sorted(p for p in root.rglob('*') if p.is_file() and included(p, root))
    checksums = root / 'checks/SHA256SUMS'
    checksums.write_text(''.join(f'{digest(p)}  {p.relative_to(root).as_posix()}\n' for p in files))
    files.append(checksums)
    archive = root / 'submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for file in sorted(files):
            rel = file.relative_to(root).as_posix()
            info = zipfile.ZipInfo(f'{root.name}/{rel}', date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, file.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        archive_files = len(z.namelist())
    (root / 'submission.zip.sha256').write_text(f'{digest(archive)}  submission.zip\n')
    print(json.dumps({**report, 'archive_files': archive_files,
                      'archive_bytes': archive.stat().st_size, 'archive_sha256': digest(archive)}, indent=2))


if __name__ == '__main__':
    main()
