#!/usr/bin/env python3
"""Check static declarations, theorem inventories and metadata before Lean verification."""
from pathlib import Path
import hashlib
import json
import re

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / 'lean/FastMulRFS'
PALOMAR = ROOT / 'lean/palomar/FastMulRFS'
SCRIPTS = ROOT / 'lean/scripts'
CHECKS = ROOT / 'checks'


def load(path):
    return json.loads(path.read_text())


def strip_comments(text):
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
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'Unclosed Lean block comment'
    return ''.join(out)


def signatures(text):
    bodies = re.findall(r'(?m)^(theorem\s+(\w+)\b[\s\S]*?) := by', strip_comments(text))
    result = {name: re.sub(r'\s+', ' ', header).strip() for header, name in bodies}
    assert len(bodies) == len(result), 'Duplicate theorem name'
    return result


def verify_targets():
    targets = load(CHECKS / 'targets.json')
    names = [t['name'] for t in targets]
    assert names and len(set(names)) == len(names)
    files = sorted(LIB.glob('*.lean'))
    modules = {'FastMulRFS.' + p.stem for p in files} | {'FastMulRFS.Solution'}
    audit = (SCRIPTS / 'Audit.lean').read_text()
    imports = re.findall(r'^import all (\S+)$', audit, re.M)
    assert len(imports) == len(modules) and set(imports) == modules
    config = load(PALOMAR / 'comparator.json')
    qualified = ['FastMulRFSChallenge.' + name for name in names]
    assert config['theorem_names'] == qualified
    assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
    assert config['challenge_module'] == 'FastMulRFS.Challenge'
    assert config['solution_module'] == 'FastMulRFS.Solution'
    results = load(SCRIPTS / 'paper-results.json')
    assert [p['name'] for p in results] == names
    labels = set(re.findall(r'\\label\{([^}]+)\}', (ROOT / 'docs/paper.tex').read_text()))
    mark = chr(96) * 2
    for item, alias in zip(results, qualified, strict=True):
        assert item['label'] in labels
        assert item['qualified'].endswith('.' + item['name'])
        assert f'("{item["label"]}", {mark}{item["qualified"]})' in audit
        assert mark + alias in audit
    challenge = (PALOMAR / 'Challenge.lean').read_text()
    solution = (PALOMAR / 'Solution.lean').read_text()
    ch, sol = signatures(challenge), signatures(solution)
    assert list(ch) == list(sol) == names
    assert ch == sol
    declarations = {p.stem: signatures(p.read_text()) for p in files}
    for item in results:
        name = item['name']
        statement = declarations[item['module']][name]
        if statement != ch[name]:
            # A type and instance can be supplied by section variables in the wrappers.
            variables = 'variable {α γ Ω : Type*} [DecidableEq α] [DecidableEq γ] [Fintype Ω]'
            assert variables in challenge and variables in solution
            head = 'theorem ' + name
            expanded = head + ' {α : Type*} [DecidableEq α]' + ch[name].removeprefix(head)
            assert statement == expanded, name
    headers = load(CHECKS / 'target-headers.json')
    assert [row['lean'] for row in headers] == qualified
    for row, name in zip(headers, names, strict=True):
        header = row['header']
        assert header.startswith('theorem ' + name)
        assert header + ' := by' in challenge and header + ' := by' in solution
        assert hashlib.sha256(header.encode()).hexdigest() == row['current_sha256']
    for p in (ROOT / 'lean').rglob('*.lean'):
        if '.lake' in p.parts or p == PALOMAR / 'Challenge.lean':
            continue
        code = strip_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', code), p
    code = strip_comments(challenge)
    assert len(re.findall(r'\bsorry\b', code)) == len(names)
    imports = r'^(?:public )?import (.*)$'
    assert re.findall(imports, code, re.M) == ['FastMulRFS.CoverageDefs']
    parent = 'Mathlib'
    for base in ('Defs', 'CounterexampleDefs', 'CoverageDefs'):
        code = strip_comments((LIB / (base + '.lean')).read_text())
        assert re.findall(imports, code, re.M) == [parent]
        assert not re.search(r'\b(theorem|lemma)\b', code)
        parent = 'FastMulRFS.' + base
    return qualified


def main():
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    names = verify_targets()
    meta = yaml.safe_load((PALOMAR / 'formalization.yaml').read_text())
    schema = load(CHECKS / 'formalization-v0.4.schema.json')
    jsonschema.validate(meta, schema)
    aligned = [item['lean'] for item in meta['alignment']['statements']]
    assert len(aligned) == len(names) and set(aligned) == set(names)
    assert meta['status']['sorry_count'] == 0
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    print(json.dumps(dict(status='pass', metadata_schema='v0.4', static_audit_only=True,
                          exact_matching_targets=len(names), proof_admissions=0), indent=2))


if __name__ == '__main__':
    main()
