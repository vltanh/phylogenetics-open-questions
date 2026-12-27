"""Compare the independent theorem statements and the Solution to the library."""
from pathlib import Path
import argparse
import json
import re
import hashlib
import zipfile
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'SamplingDefs', 'Algebra', 'Model', 'Sampling']
TARGETS = [name for module in MODULES
           for name in re.findall(r'^theorem (\w+)\b',
                                  (ROOT / 'lean/CoalescentPCA' / f'{module}.lean').read_text(), re.M)]
assert TARGETS and len(TARGETS) == len(set(TARGETS))


def module_body(name):
    s = (ROOT / 'lean/CoalescentPCA' / f'{name}.lean').read_text()
    s = re.sub(r'^import .*\n', '', s, flags=re.M)
    s = s.replace('noncomputable section\n', '', 1)
    s = s.replace('namespace CoalescentPCA\n', '', 1)
    s = s.rsplit('end CoalescentPCA', 1)[0].strip()
    return s


def outputs():
    prefix = 'import Mathlib\n\nnoncomputable section\nnamespace CoalescentPCAChallenge\n'
    solution = prefix + '\n\n'.join(f'section {m}\n{module_body(m)}\nend {m}' for m in MODULES)
    solution += '\n\nend CoalescentPCAChallenge\n'
    headers = {}
    for m in MODULES:
        text = module_body(m)
        for match in re.finditer(r'^theorem (\w+)\b([\s\S]*?) := by\n', text, re.M):
            if match.group(1) in TARGETS:
                headers[match.group(1)] = match.group(0).removesuffix('by\n')
    assert set(headers) == set(TARGETS), set(TARGETS) - set(headers)
    challenge = prefix + '\nsection Definitions\n' + module_body('Defs') + '\n\n' + module_body('SamplingDefs') + '\nend Definitions\n'
    challenge += '\nopen MeasureTheory ProbabilityTheory Filter\nopen scoped Topology RealInnerProductSpace\n\n'
    challenge += '\n\n'.join(headers[n] + 'by\n  sorry' for n in TARGETS)
    challenge += '\n\nend CoalescentPCAChallenge\n'
    config = {'challenge_module': 'CoalescentPCA.Challenge', 'solution_module': 'CoalescentPCA.Solution',
              'theorem_names': ['CoalescentPCAChallenge.'+n for n in TARGETS],
              'definition_names': [], 'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    audit = 'import CoalescentPCA\nimport CoalescentPCA.Solution\n\n'
    for namespace in ('CoalescentPCA', 'CoalescentPCAChallenge'):
        audit += ''.join(f'#print axioms {namespace}.{n}\n' for n in TARGETS)
    return {'lean/palomar/CoalescentPCA/Challenge.lean': challenge,
            'lean/palomar/CoalescentPCA/Solution.lean': solution,
            'lean/palomar/CoalescentPCA/comparator.json': json.dumps(config, indent=2)+'\n',
            'lean/scripts/Audit.lean': audit}


def verify():
    for name, expected in outputs().items():
        assert (ROOT/name).read_text() == expected, name
    for p in (ROOT/'lean').rglob('*.lean'):
        if p.name == 'Challenge.lean' or '.lake' in p.parts:
            continue
        assert not re.search(r'^\s*(axiom|unsafe)\b|\b(sorry|admit|sorryAx|native_decide)\b', p.read_text(), re.M), p
    schema = json.loads((ROOT/'checks/formalization.schema.json').read_text())
    metadata = yaml.safe_load((ROOT/'lean/palomar/CoalescentPCA/formalization.yaml').read_text())
    jsonschema.validate(metadata, schema)
    aligned = [entry['lean'] for entry in metadata['alignment']['statements']]
    assert len(aligned) == len(TARGETS)
    assert set(aligned) == {'CoalescentPCAChallenge.' + name for name in TARGETS}
    assert (ROOT/'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name'] == 'CoalescentPCA'
    assert manifest['packages'][0]['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(f'Static sources, definitions, {len(TARGETS)} signatures, metadata, and pins match.')


def bundle():
    excluded = {'.aux', '.log', '.out', '.toc', '.pyc'}
    paths = sorted(p for p in ROOT.rglob('*') if p.is_file() and p.suffix not in excluded
                   and '.lake' not in p.parts and '__pycache__' not in p.parts and p.name not in {'submission.zip', 'SHA256SUMS', 'ARCHIVE_SHA256'})
    digest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in paths)
    (ROOT/'SHA256SUMS').write_text(digest)
    paths.append(ROOT/'SHA256SUMS')
    with zipfile.ZipFile(ROOT/'submission.zip', 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in paths:
            zi = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), date_time=(1980,1,1,0,0,0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o100644 << 16
            z.writestr(zi, p.read_bytes())
    sha = hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
    (ROOT/'ARCHIVE_SHA256').write_text(sha+'  submission.zip\n')
    print('Archive SHA-256:', sha)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--bundle', action='store_true')
    args = ap.parse_args()
    if not args.check:
        for name, content in outputs().items():
            (ROOT/name).write_text(content)
    verify()
    if args.bundle:
        bundle()
