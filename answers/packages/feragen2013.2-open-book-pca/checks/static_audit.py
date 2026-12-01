#!/usr/bin/env python3
"""Reproducible source-only audit. Does not invoke Lean, Lake, or Comparator."""
from pathlib import Path
import sys
sys.dont_write_bytecode = True
import hashlib
import importlib.util
import json
import re
import yaml
import jsonschema

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'


def strip_comments(text):
    # Lean supports nested block comments; preserve code precisely enough for
    # forbidden-token and placeholder scanning.
    out=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2;continue
        if depth and text.startswith('-/',i):depth-=1;i+=2;continue
        if depth:i+=1;continue
        if text.startswith('--',i):
            end=text.find('\n',i)
            i=len(text) if end<0 else end
            continue
        out.append(text[i]);i+=1
    assert depth==0
    return ''.join(out)


def check_nesting(path):
    stack=[]
    code=strip_comments(path.read_text())
    for line_number,line in enumerate(code.splitlines(),1):
        match=re.fullmatch(r'\s*(?:(?:noncomputable\s+)?section(?:\s+(\S+))?|namespace\s+(\S+)|end(?:\s+(\S+))?)\s*',line)
        if not match:continue
        section_name,namespace_name,end_name=match.groups()
        if re.match(r'\s*(?:noncomputable\s+)?section\b',line):
            stack.append(('section',section_name or '',line_number))
        elif namespace_name:
            stack.append(('namespace',namespace_name,line_number))
        else:
            assert stack,(path,line_number,'unmatched end')
            kind,name,opened=stack.pop()
            assert end_name is None or end_name==name,(path,line_number,'mismatched end',kind,name,opened)
    assert not stack,(path,'unclosed sections/namespaces',stack)


def run():
    spec=importlib.util.spec_from_file_location('sync_palomar',LEAN/'scripts/sync_palomar.py')
    sync=importlib.util.module_from_spec(spec);spec.loader.exec_module(sync)
    sync.run(check=True)
    library=list((LEAN/'BookPCA').glob('*.lean'))
    solution=LEAN/'palomar/BookPCA/Solution.lean'
    challenge=LEAN/'palomar/BookPCA/Challenge.lean'
    for p in library+[solution,challenge]:check_nesting(p)
    for p in library+[solution]:
        code=strip_comments(p.read_text())
        for token in ['sorry','admit','axiom','unsafe']:
            assert not re.search(r'\b'+token+r'\b',code),(p,token)
    names=json.loads((LEAN/'palomar/BookPCA/comparator.json').read_text())['theorem_names']
    ccode=strip_comments(challenge.read_text())
    assert len(re.findall(r'\bsorry\b',ccode))==len(names)==35
    for p in [challenge,solution]:
        assert re.findall(r'^import\s+(.+)$',p.read_text(),re.M)==['Mathlib']
    mapping=json.loads((ROOT/'docs/proof-map.json').read_text())
    for item in mapping:
        name=item['lean'].split('.')[-1]
        module=item['module'].split('.')[-1]
        h=sync.theorem_header((LEAN/'BookPCA'/f'{module}.lean').read_text(),name)
        assert h==sync.theorem_header(challenge.read_text(),name)
        assert h==sync.theorem_header(solution.read_text(),name)
    paper=(ROOT/'docs/paper.tex').read_text()
    assert len(re.findall(r'\\begin\{(?:lemma|theorem|corollary|proposition)\}',paper))==10
    metadata=yaml.safe_load((LEAN/'palomar/BookPCA/formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata,schema)
    assert len(metadata['alignment']['statements'])==len(mapping)
    assert [(x['source'],x['lean']) for x in metadata['alignment']['statements']]==[(x['paper'],x['challenge']) for x in mapping]
    assert all(x['status']=='source-reviewed, uncompiled' for x in metadata['alignment']['statements'])
    manifest=json.loads((LEAN/'lake-manifest.json').read_text())
    mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    assert manifest['name']=='BookPCA'
    for p in ROOT.rglob('*'):
        if p.is_file() and p.suffix in {'.lean','.py','.md','.json','.yaml','.toml','.tex','.txt'} and 'submission' not in p.parts:
            data=p.read_text()
            assert data.endswith('\n') and not data.endswith('\n\n'),(p,'final newline')
            assert all(line==line.rstrip() for line in data.splitlines()),(p,'trailing whitespace')
    source_files=sorted(library+[solution,challenge,ROOT/'docs/paper.tex',
        LEAN/'palomar/BookPCA/formalization.yaml'])
    return {'status':'passed','lean_compiled':False,'kernel_audit_run':False,'comparator_run':False,
        'proof_modules':len(library),'paper_numbered_results':10,'aligned_theorems':len(mapping),
        'solution_proof_placeholders':0,'intentional_challenge_placeholders':len(names),
        'mathlib_commit':mathlib['rev'],'schema_version':metadata['version'],
        'full_independent_replay':'byte-for-byte match','signature_alignment':'exact source match','namespace_section_nesting':'balanced in every module and standalone file',
        'sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in source_files},
        'limitation':'Static source checks do not establish Lean elaboration or kernel validity.'}

if __name__=='__main__':
    report=run()
    (ROOT/'checks/static-audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
