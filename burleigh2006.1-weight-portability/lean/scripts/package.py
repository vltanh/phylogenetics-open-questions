#!/usr/bin/env python3
"""Deterministic independent Palomar snapshots and source-only audit."""
from pathlib import Path
import argparse, hashlib, json, re, zipfile
ROOT=Path(__file__).resolve().parents[2]
MODULES=['Defs', 'Observation', 'Rigidity', 'Panels', 'Local', 'Witness']
TARGETS={'Observation': ['observed_formula', 'log_likelihood', 'likelihood_order', 'population_score_gap', 'population_score_gap_pos'], 'Rigidity': ['ratios_from_integer_panels'], 'Panels': ['portability_iff'], 'Local': ['proportional_rigidity_on', 'portability_interval_iff', 'interval_decision_change'], 'Witness': ['three_gene_reversal', 'witness_no_common_weights', 'witness_difference', 'returning_winner', 'returning_difference', 'witness_low_posterior', 'witness_high_posterior', 'witness_posterior_bounds', 'arbitrarily_decisive']}
PAL=ROOT/'lean/palomar/GeneWeights'

def body(module):
    s=(ROOT/f'lean/GeneWeights/{module}.lean').read_text()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace('open scoped BigOperators Topology\n','')
    s=s.replace('namespace GeneWeights\n','',1)
    assert s.rstrip().endswith('end GeneWeights')
    return s.rstrip()[:-len('end GeneWeights')].strip()+'\n'

def signature(module,name):
    s=body(module)
    marker=f'theorem {name} '
    begin=s.index(marker)
    end=s.index(' := by',begin)
    return s[begin:end]

def snapshots():
    common='import Mathlib\n\nopen scoped BigOperators Topology\nnamespace GeneWeightsChallenge\n\n'
    sol=common+''.join(f'section Part{i}\n{body(m)}\nend Part{i}\n\n'
                       for i,m in enumerate(MODULES))+'end GeneWeightsChallenge\n'
    challenge=common+'section Definitions\n'+body('Defs')+'end Definitions\n\n'
    challenge+='variable {ι : Type*} [Fintype ι] [DecidableEq ι]\n\n'
    for m,names in TARGETS.items():
        for name in names: challenge+=signature(m,name)+' := by\n  sorry\n\n'
    challenge+='end GeneWeightsChallenge\n'
    return {'Solution.lean':sol,'Challenge.lean':challenge}

def strip_comments(s):
    s=re.sub(r'/\-.*?\-/','',s,flags=re.S)
    return re.sub(r'--[^\n]*','',s)

def audit():
    expected=snapshots()
    for name,text in expected.items(): assert (PAL/name).read_text()==text, f'stale {name}'
    bad=re.compile(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b')
    for m in MODULES+['Main']:
        assert not bad.search(strip_comments((ROOT/f'lean/GeneWeights/{m}.lean').read_text())),m
    assert not bad.search(strip_comments(expected['Solution.lean']))
    for name in expected:
        imports=re.findall(r'^import (.*)$',expected[name],re.M)
        assert imports==['Mathlib'],(name,imports)
    challenge_holes=len(re.findall(r'\bsorry\b',strip_comments(expected['Challenge.lean'])))
    assert challenge_holes==sum(map(len,TARGETS.values()))
    config=json.loads((PAL/'comparator.json').read_text())
    assert config['theorem_names']==['GeneWeightsChallenge.'+n for ns in TARGETS.values() for n in ns]
    result={'status':'passed','method':'exact source snapshot and declaration signature comparison',
            'modular_source_lines':sum(len((ROOT/f'lean/GeneWeights/{m}.lean').read_text().splitlines()) for m in MODULES+['Main']),
            'proof_modules':MODULES,'solution_proof_holes':0,'custom_axiom_declarations':0,
            'intentional_challenge_holes':challenge_holes,'independent_imports':['Mathlib'],
            'lean_compiled':False,'kernel_checked':False,'comparator_run':False,
            'main_results':config['theorem_names']}
    (ROOT/'checks/source-audit.json').write_text(json.dumps(result,indent=2)+'\n')
    import yaml, jsonschema
    schema=json.loads((PAL/'v0.4.schema.json').read_text())
    metadata=yaml.safe_load((PAL/'formalization.yaml').read_text())
    jsonschema.validate(metadata,schema)
    validation={'status':'passed','schema':'Palomar v0.4','schema_source':'official bundled schema',
                'metadata_file':'lean/palomar/GeneWeights/formalization.yaml','lean_compiled':False}
    (ROOT/'checks/metadata-validation.json').write_text(json.dumps(validation,indent=2)+'\n')
    print(json.dumps(result,indent=2))
    print(json.dumps(validation,indent=2))

def manifest_and_zip():
    paths=sorted(p for p in ROOT.rglob('*') if p.is_file() and p.name not in
                 {'palomar-submission.zip','palomar-submission.zip.sha256','SHA256SUMS','archive-verification.json'} and '__pycache__' not in p.parts)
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
    report={'status':'passed','members':len(paths),'archive_sha256':digest,
            'verification':'exact member list, byte-for-byte source equality, manifest SHA256, ZIP CRC'}
    for line in manifest.splitlines():
        sha,name=line.split('  ',1)
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==sha
    (ROOT/'checks/archive-verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    print('Archive: '+str(archive))

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--check',action='store_true');ap.add_argument('--zip',action='store_true')
    args=ap.parse_args()
    if not args.check:
        PAL.mkdir(parents=True,exist_ok=True)
        for name,text in snapshots().items(): (PAL/name).write_text(text)
    audit()
    if args.zip: manifest_and_zip()
