#!/usr/bin/env python3
"""Deterministic independent Palomar snapshots and source-only audit."""
from pathlib import Path
import argparse, hashlib, json, re, zipfile
ROOT=Path(__file__).resolve().parents[2]
MODULES=['Defs','Trees','Parity','Laws','Bootstrap','Main']
TARGETS={
'Trees':['restrict_bicomb_flip','bicomb_clade_rule'],
'Parity':['proper_restrictions_equal','clade_gap'],
'Laws':['complete_coverage_iff'],
'Bootstrap':['majority_low_bound','majority_high_bound'],
'Main':['centered_witness','bootstrap_separation']}
PAL=ROOT/'lean/palomar/CompleteCoverage'

def body(module):
    s=(ROOT/f'lean/CompleteCoverage/{module}.lean').read_text()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace('namespace CompleteCoverage\n','',1)
    s=s.replace('universe u v\n', '')
    assert s.rstrip().endswith('end CompleteCoverage')
    return s.rstrip()[:-len('end CompleteCoverage')].strip()+'\n'

def signature(module,name):
    s=body(module)
    marker=f'theorem {name} '
    begin=s.index(marker)
    end=s.index(' := by',begin)
    return s[begin:end]

def snapshots():
    common='import Mathlib\n\nnamespace CompleteCoverageChallenge\n\nuniverse u v\n\n'
    sol=common+''.join(f'section Part{i}\n{body(m)}\nend Part{i}\n\n'
                       for i,m in enumerate(MODULES))+'end CompleteCoverageChallenge\n'
    laws=body('Laws')
    laws=laws[laws.index('/-- Every finite distribution'):laws.index('noncomputable def Law.ofFunction')]
    challenge=common+'section Definitions\n'+body('Defs')+'end Definitions\n\n'
    challenge+='open scoped BigOperators\nsection Laws\nvariable {α : Type u} [DecidableEq α] [Fintype α]\n\n'+laws+'end Laws\n\n'
    for module, names in TARGETS.items():
        for name in names:
            header = signature(module, name)
            challenge += 'section\n'
            if 'α' in header:
                challenge += 'variable {α : Type u} [DecidableEq α]'
                if module != 'Trees':
                    challenge += ' [Fintype α]'
                challenge += '\n'
            challenge += header + ' := by\n  sorry\nend\n\n'
    challenge+='end CompleteCoverageChallenge\n'
    return {'Solution.lean':sol,'Challenge.lean':challenge}

def strip_comments(s):
    s=re.sub(r'/\-.*?\-/','',s,flags=re.S)
    return re.sub(r'--[^\n]*','',s)

def audit():
    expected=snapshots()
    for name,text in expected.items(): assert (PAL/name).read_text()==text, f'stale {name}'
    bad=re.compile(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b')
    for m in MODULES:
        assert not bad.search(strip_comments((ROOT/f'lean/CompleteCoverage/{m}.lean').read_text())),m
    assert not bad.search(strip_comments(expected['Solution.lean']))
    for name in expected:
        imports=re.findall(r'^import (.*)$',expected[name],re.M)
        assert imports==['Mathlib'],(name,imports)
    challenge_holes=len(re.findall(r'\bsorry\b',strip_comments(expected['Challenge.lean'])))
    assert challenge_holes==sum(map(len,TARGETS.values()))
    config=json.loads((PAL/'comparator.json').read_text())
    assert config['theorem_names']==['CompleteCoverageChallenge.'+n for ns in TARGETS.values() for n in ns]
    print('Definitions and nine target signatures match. The Solution has no proof admissions.')

def manifest_and_zip():
    paths=sorted(p for p in ROOT.rglob('*') if p.is_file() and p.name not in
                 {'palomar-submission.zip','palomar-submission.zip.sha256','SHA256SUMS','archive-verification.json'} and not any(part in {'.lake', '__pycache__'} for part in p.parts))
    manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(ROOT))+'\n' for p in paths)
    (ROOT/'SHA256SUMS').write_text(manifest)
    paths.append(ROOT/'SHA256SUMS')
    with zipfile.ZipFile(ROOT/'palomar-submission.zip','w',zipfile.ZIP_DEFLATED) as z:
        for p in sorted(paths):
            info=zipfile.ZipInfo(str(p.relative_to(ROOT)),(2026,11,30,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o644<<16
            z.writestr(info,p.read_bytes())
    archive=ROOT/'palomar-submission.zip'
    with zipfile.ZipFile(archive) as z:
        assert set(z.namelist()) == {str(p.relative_to(ROOT)) for p in paths}
        for p in paths: assert z.read(str(p.relative_to(ROOT))) == p.read_bytes()
        assert z.testzip() is None
    digest=hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT/'palomar-submission.zip.sha256').write_text(digest+'  palomar-submission.zip\n')
    for line in manifest.splitlines():
        sha,name=line.split('  ',1)
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==sha
    print('Archive: '+str(archive))

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--check',action='store_true');ap.add_argument('--zip',action='store_true')
    args=ap.parse_args()
    if not args.check:
        PAL.mkdir(parents=True,exist_ok=True)
        for name,text in snapshots().items(): (PAL/name).write_text(text)
    audit()
    if args.zip: manifest_and_zip()
