#!/usr/bin/env python3
"""Source/metadata/package checks. This does not elaborate or run Lean."""
import importlib.util
import json
import re
from pathlib import Path
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]

def uncomment(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i]); i += 1
    assert depth == 0, 'Unbalanced block comment'
    return ''.join(out)

def main():
    suites=[]
    for name,key in [('sync_palomar','SBDSpan'),('sync_atr_palomar','ATRSpan')]:
        spec=importlib.util.spec_from_file_location(name,ROOT/'lean/scripts'/f'{name}.py')
        sync=importlib.util.module_from_spec(spec);spec.loader.exec_module(sync)
        for path,expected in sync.generated().items():
            assert path.read_text()==expected, f'Stale independent definitions/target statements: {path}'
        suites.append((key,sync))
    challenges={ROOT/f'lean/palomar/{key}/Challenge.lean':len(sync.TARGETS) for key,sync in suites}
    lean_files=sorted((ROOT/'lean').rglob('*.lean'))
    for path in lean_files:
        code=uncomment(path.read_text())
        if path in challenges:
            assert len(re.findall(r'\bsorry\b',code))==challenges[path]
            assert re.findall(r'^import (.+)$',code,re.M)==['Mathlib']
        else:
            assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',code), path
    schema=json.loads((ROOT/'lean/palomar/formalization.schema.json').read_text())
    for key,sync in suites:
        metadata=yaml.safe_load((ROOT/f'lean/palomar/{key}/formalization.yaml').read_text())
        jsonschema.Draft7Validator(schema).validate(metadata)
        assert metadata['status']['compiled'] is True
        assert metadata['status']['kernel_verified'] is True
        assert metadata['status']['result_label']=='Partial'
        assert len(metadata['alignment']['statements'])==len(sync.TARGETS)
        config=json.loads((ROOT/f'lean/palomar/{key}/comparator.json').read_text())
        assert config['enable_nanoda'] is True
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    tex=(ROOT/'docs/paper.tex').read_text()
    assert tex.count('\\begin{theorem}')+tex.count('\\begin{lemma}')==12
    assert b'%PDF-'==(ROOT/'docs/paper.pdf').read_bytes()[:5]
    ranks=json.loads((ROOT/'checks/results/star-ranks.json').read_text())
    cases=ranks['fixed_composition_cases']+ranks['variable_composition_cases']
    assert ranks['status']=='passed' and sum(c['star_distributions'] for c in cases)==615
    assert '1456 exact coefficient identities' in (ROOT/'checks/results/finite-differences.txt').read_text()
    for name in ['atr_tree_results.json','atr_basis_results.json','atr-tree-upper-results.json','atr_residual_results.json','sbd-nonsingular-results.json']:
        assert json.loads((ROOT/'checks'/name).read_text())['status']=='passed'
    print(json.dumps({'status':'passed','lean_files_reviewed':len(lean_files),'comparator_targets':sum(len(sync.TARGETS) for _,sync in suites),'source_admissions_outside_challenge':0,'independent_challenge':'definitions and statement signatures match exactly','metadata_schema':'official v0.4 valid','mathematical_examples':615,'finite_difference_identities':1456,'scope':'static package checks'},indent=2))

if __name__=='__main__':
    main()
