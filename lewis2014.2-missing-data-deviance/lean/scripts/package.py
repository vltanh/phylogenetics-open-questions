#!/usr/bin/env python3
"""Synchronize independent Comparator files and create a reproducible archive.

This is a static packaging check. It never compiles Lean or invokes Palomar.
Run --sync after deliberate theorem-header/definition edits; run --check to
detect drift without changing the source package; run --archive to package.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile

ROOT=Path(__file__).resolve().parents[2]
LEAN=ROOT/'lean'
DEST=LEAN/'palomar/MissingGG'
TARGETS={
 'Score': ['score_is_risk','risk_gap','score_minimizes','score_unique_minimizer',
           'fractional_correction','fractional_exact_iff','score_decomposition',
           'mean_mismatch_nonneg'],
 'Bins': ['subset_zeta','presence_inversion','presence_total','conditional_presence_total'],
 'Counts':['coeff_eq_enumeration','count_expectation_exact','mixture_count_expectation',
           'posterior_average_is_not_product'],
 'Invariance':['masked_score_invariant','deterministic_score_zero'],
 'JC':['jc_predictive_bins','jc_completion_bins'],
 'LogBounds':['jc_observed_marginal'],
 'Witness':['raw_ranking_reversal','phycas_ranking_reversal'],
}


def header(module,name):
    text=(LEAN/f'MissingGG/{module}.lean').read_text()
    start=text.index('theorem '+name)
    return text[start:text.index(':=',start)].rstrip()


def explicit_args(declaration):
    """Names in top-level parenthesized binders before the result colon."""
    text=declaration.split(' ',2)[2]
    args=[]
    i=0
    while i<len(text):
        if text[i]==':':break
        if text[i] in '({[':
            opening=text[i]
            closing={'(':')','{':'}','[':']'}[opening]
            start=i+1
            depth=1
            i+=1
            while depth:
                if text[i]==opening:depth+=1
                if text[i]==closing:depth-=1
                i+=1
            if opening=='(':
                names=text[start:i-1].split(':',1)[0].strip()
                args.extend(names.split())
        else:i+=1
    return ' '.join(args)


def expected():
    defs=(LEAN/'MissingGG/Defs.lean').read_text()
    start=defs.index('namespace MissingGG')
    shared=defs[start:]
    intro='module\n\npublic import Mathlib\n\n@[expose] public section\n\n'
    challenge=intro+'-- BEGIN SHARED DEFINITIONS\n'+shared+'-- END SHARED DEFINITIONS\n\n'
    solution='module\n\npublic import MissingGG.Main\n\n@[expose] public section\n\n'
    common=('namespace MissingGGChallenge\nopen MissingGG\nopen scoped BigOperators\n\n'
      'variable {Ω Λ J A K : Type*}\n'
      '  [Fintype Ω] [Fintype Λ] [Fintype J] [Fintype A] [Fintype K] [DecidableEq K]\n\n')
    challenge+=common
    solution+=common
    names=[]
    for module,targets in TARGETS.items():
        for name in targets:
            decl=header(module,name)
            challenge+=decl+' := by\n  sorry\n\n'
            args=explicit_args(decl)
            call='MissingGG.'+name+(' '+args if args else '')
            solution+=decl+' := by\n  exact '+call+'\n\n'
            names.append('MissingGGChallenge.'+name)
    challenge+='end MissingGGChallenge\n'
    solution+='end MissingGGChallenge\n'
    comparator={
      'challenge_module':'MissingGG.Challenge','solution_module':'MissingGG.Solution',
      'theorem_names':names,'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    return {'Challenge.lean':challenge,'Solution.lean':solution,
      'comparator.json':json.dumps(comparator,indent=2)+'\n'},names


def check_or_sync(sync=False):
    files,names=expected()
    DEST.mkdir(parents=True,exist_ok=True)
    for name,value in files.items():
        path=DEST/name
        if sync:path.write_text(value)
        assert path.read_text()==value, f'stale {path}; inspect then run --sync'
    suspicious=r'\b(sorry|admit|axiom|implemented_by|native_decide|unsafe)\b'
    for path in (LEAN/'MissingGG').glob('*.lean'):
        # Remove comments; proof-development commands must contain no admission.
        code=re.sub(r'/\-.*?\-/','',path.read_text(),flags=re.S)
        code=re.sub(r'--[^\n]*','',code)
        assert not re.search(suspicious,code), f'unsupported proof shortcut in {path}'
    assert not re.search(suspicious,(DEST/'Solution.lean').read_text())
    assert (DEST/'Challenge.lean').read_text().count('\n  sorry\n')==len(names)
    assert 'import MissingGG.' not in (DEST/'Challenge.lean').read_text()
    manifest=json.loads((LEAN/'lake-manifest.json').read_text())
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    result={'targets':len(names),'challenge_holes':len(names),'proof_library_admissions':0,
      'definition_and_statement_sync':'passed','toolchain_manifest':'passed',
      'compilation':'not run','comparator':'not run','nanoda':'not run'}
    (ROOT/'checks/package-results.json').write_text(json.dumps(result,indent=2)+'\n')
    return result


def archive():
    dest=ROOT/'palomar-submission.zip'
    selected=[]
    for path in ROOT.rglob('*'):
        if not path.is_file():continue
        rel=path.relative_to(ROOT)
        if any(part in ('.lake','__pycache__','tmp') for part in rel.parts):continue
        if path.suffix in ('.aux','.out','.log','.pyc','.zip','.png'):continue
        if rel.as_posix()=='checks/SHA256SUMS':continue
        selected.append((rel,path))
    checksums=''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {r.as_posix()}\n'
                      for r,p in sorted(selected))
    sums=ROOT/'checks/SHA256SUMS'
    sums.write_text(checksums)
    selected.append((sums.relative_to(ROOT),sums))
    with zipfile.ZipFile(dest,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for rel,path in sorted(selected):
            info=zipfile.ZipInfo(rel.as_posix(),date_time=(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,path.read_bytes())
    return {'archive':dest.name,'files':len(selected),'sha256':hashlib.sha256(dest.read_bytes()).hexdigest()}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--sync',action='store_true')
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--archive',action='store_true')
    args=parser.parse_args()
    print(json.dumps(check_or_sync(args.sync),indent=2))
    if args.archive:print(json.dumps(archive(),indent=2))
