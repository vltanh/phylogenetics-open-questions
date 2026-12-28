"""Reproduce the standalone Lean package and its source archive."""
from pathlib import Path
import argparse, hashlib, json, re, zipfile

ROOT=Path(__file__).resolve().parents[1]
MODULES=['Defs','Center','Selection','Stability','Witness']
TARGETS=['center_cost_expand','center_cost_square','center_cost_nonpos','center_cost_pos',
         'positive_center_ray_unique','other_center_ray_negative','nonnegative_center_saving',
         'line_gain_identity','flat_optimal_from_gain_order','scree_increment',
         'nested_selected_factors','nonincreasing_scree','strict_center_stable',
         'strict_spine_stable','center_depth_error','inactive_center_penalty',
         'selected_gain_regret','selected_plus_inactive_regret','critical_first_moments',
         'critical_folded_moments','critical_second_moments','critical_spine_optimal',
         'critical_threshold','diagonal_coordinate_loss']

def body(mod):
    s=(ROOT/'lean'/'CoordinateFlats'/f'{mod}.lean').read_text()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace('noncomputable section\n','',1).replace('namespace CoordinateFlats\n','',1)
    return s.rsplit('end CoordinateFlats',1)[0].strip()

def outputs():
    prefix='import Mathlib\n\nnoncomputable section\nnamespace CoordinateFlatsChallenge\n'
    headers={}
    for mod in MODULES:
        for match in re.finditer(r'^theorem (\w+)\b([\s\S]*?) := by\n',body(mod),re.M):
            if match.group(1) in TARGETS:
                headers[match.group(1)]=match.group(0).removesuffix('by\n')
    assert set(headers)==set(TARGETS),set(TARGETS)-set(headers)
    challenge=prefix+'section Definitions\n'+body('Defs')+'\nend Definitions\n\n'
    challenge+='\n\n'.join(headers[t]+'by\n  sorry' for t in TARGETS)
    challenge+='\n\nend CoordinateFlatsChallenge\n'
    solution=prefix+'\n\n'.join('section '+mod+'\n'+body(mod)+'\nend '+mod for mod in MODULES)
    solution+='\n\nend CoordinateFlatsChallenge\n'
    config={'challenge_module':'CoordinateFlats.Challenge','solution_module':'CoordinateFlats.Solution',
            'theorem_names':['CoordinateFlatsChallenge.'+t for t in TARGETS],
            'definition_names':[],
            'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    return {
      'lean/palomar/CoordinateFlats/Challenge.lean':challenge,
      'lean/palomar/CoordinateFlats/Solution.lean':solution,
      'lean/palomar/CoordinateFlats/comparator.json':json.dumps(config,indent=2)+'\n',
      'lean/scripts/Audit.lean':'import CoordinateFlats\nimport CoordinateFlats.Solution\n'+'\n'.join('#print axioms CoordinateFlats.'+t for t in TARGETS)+'\n'}

def verify():
    for name,expected in outputs().items():
        assert (ROOT/name).read_text()==expected,name
    for p in (ROOT/'lean').rglob('*.lean'):
        if p.name=='Challenge.lean': continue
        assert not re.search(r'^\s*(axiom|unsafe)\b|\b(sorry|admit|sorryAx|native_decide)\b',p.read_text(),re.M),p
    metadata=(ROOT/'lean/palomar/CoordinateFlats/formalization.yaml').read_text()
    assert 'version: v0.4' in metadata and 'review:' in metadata and 'sources:' in metadata
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['packages'][0]['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print('Static checks: definitions, %d matching targets, no development holes, metadata and pins.'%len(TARGETS))

def bundle():
    paths=sorted(p for p in ROOT.rglob('*') if p.is_file() and p.suffix not in {'.aux','.log','.out','.toc','.pyc'}
                 and not {'.lake', '__pycache__'}.intersection(p.relative_to(ROOT).parts)
                 and p.name not in {'submission.zip','SHA256SUMS','ARCHIVE_SHA256'})
    (ROOT/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in paths))
    paths.append(ROOT/'SHA256SUMS')
    with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in paths:
            zi=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),date_time=(1980,1,1,0,0,0))
            zi.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(zi,p.read_bytes())
    (ROOT/'ARCHIVE_SHA256').write_text(hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()+'  submission.zip\n')
    print('Bundle SHA256:',(ROOT/'ARCHIVE_SHA256').read_text().strip())

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');ap.add_argument('--bundle',action='store_true');args=ap.parse_args()
    if not args.check:
        for name,content in outputs().items():
            p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(content)
    verify()
    if args.bundle:bundle()
