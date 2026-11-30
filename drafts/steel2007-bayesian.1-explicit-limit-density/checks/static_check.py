#!/usr/bin/env python3
"""Validate the source dossier without elaborating or compiling Lean.

Checks literal target signatures (including all let-bindings), copied definitions,
proof-placeholder exclusion, official metadata schema and pinned dependencies.
"""
from __future__ import annotations
import hashlib,json,re
from pathlib import Path
import jsonschema,yaml

ROOT=Path(__file__).resolve().parents[1]
PALOMAR=ROOT/'lean/palomar/StarDensity'


def without_comments(text):
    # Lean supports nested block comments; handle nesting rather than a regex shortcut.
    out=[];i=0;depth=0
    while i<len(text):
        if depth:
            if text.startswith('/-',i): depth+=1;i+=2
            elif text.startswith('-/',i): depth-=1;i+=2
            else:i+=1
        elif text.startswith('/-',i): depth=1;i+=2
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    assert depth==0,'unterminated block comment'
    return ''.join(out)


def signature(text,name):
    # Match the proof's ':= by', not ':=' inside a let-expression in a target.
    pat=r'(?m)^(?:theorem|lemma) '+re.escape(name)+r'\b([\s\S]*?)\s*:=\s*by\b'
    matches=list(re.finditer(pat,text))
    assert len(matches)==1,f'expected one declaration: {name}'
    return matches[0].group(1).rstrip()


def definition_block(text):
    begin=text.index('def scalarSum ')
    ends=[i for tok in ['\ntheorem ','\nlemma ','\nend\n'] if (i:=text.find(tok,begin))>=0]
    return text[begin:min(ends)].strip()


def main():
    ch=(PALOMAR/'Challenge.lean').read_text()
    so=(PALOMAR/'Solution.lean').read_text()
    defs=(ROOT/'lean/StarDensity/Defs.lean').read_text()
    library='\n'.join(p.read_text() for p in sorted((ROOT/'lean/StarDensity').glob('*.lean')))
    cfg=json.loads((PALOMAR/'comparator.json').read_text())
    names=[n.removeprefix('StarDensityChallenge.') for n in cfg['theorem_names']]
    assert len(names)==len(set(names))==21
    assert all(n.startswith('StarDensityChallenge.') for n in cfg['theorem_names'])
    for n in names:
        assert signature(ch,n)==signature(so,n),f'Challenge/Solution mismatch: {n}'
        assert signature(ch,n)==signature(library,n),f'Challenge/library mismatch: {n}'
    assert definition_block(ch)==definition_block(so)==definition_block(defs), 'definition block mismatch'
    defnames=re.findall(r'(?m)^def (\w+)\b',definition_block(defs))
    assert cfg['definition_names']==['StarDensityChallenge.'+n for n in defnames]
    assert len(defnames)==16
    assert re.findall(r'(?m)^import (.+)$',ch)==['Mathlib']
    assert re.findall(r'(?m)^import (.+)$',so)==['Mathlib']
    assert len(re.findall(r'\bsorry\b',without_comments(ch)))==len(names)
    for path in list((ROOT/'lean/StarDensity').glob('*.lean'))+[PALOMAR/'Solution.lean']:
        text=without_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|sorryAx)\b',text),f'proof placeholder: {path}'
        assert not re.search(r'(?m)^\s*(?:axiom|unsafe\s+(?:def|theorem)|opaque)\b',text),f'axiom/unsafe declaration: {path}'
    assert set(cfg['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
    assert cfg['enable_nanoda'] is True
    metadata=yaml.safe_load((PALOMAR/'formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata,schema)
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    expected='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert mathlib['rev']==mathlib['inputRev']==expected
    assert expected in (ROOT/'lean/lakefile.toml').read_text()
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    result={'status':'passed','targets':len(names),'copied_definitions':len(defnames),
      'challenge_solution_signatures':'literal equality including all let-bindings',
      'challenge_library_signatures':'literal equality',
      'definitions':'byte-identical source blocks in Defs, Challenge and Solution',
      'challenge_and_solution_imports':'Mathlib only',
      'proof_placeholders':'only deliberate Challenge target holes',
      'project_axioms_or_unsafe_declarations':False,'metadata':'official v0.4 schema valid',
      'dependencies':'toolchain and exact Mathlib SHA consistent',
      'schema_sha256':hashlib.sha256((ROOT/'checks/formalization-v0.4.schema.json').read_bytes()).hexdigest(),
      'Lean_elaboration_compilation_kernel':'not run','Comparator_NanoDa':'not run'}
    (ROOT/'checks/static-results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
