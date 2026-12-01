#!/usr/bin/env python3
"""Audit source alignment and build a deterministic archive; never invokes Lean."""
import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT/'lean/palomar/MPPHTwoApprox'
BLOCKED = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b')

def stripped(s):
    s = re.sub(r'/\-[\s\S]*?\-/', '', s)
    return re.sub(r'--[^\n]*','',s)

def signatures(s):
    return {m.group(1):' '.join(m.group(2).split()) for m in re.finditer(
        r'\btheorem\s+(\w+)\b([\s\S]*?)\s*:=',stripped(s))}

def audit(allow_missing_pdf=False):
    challenge=(PAL/'Challenge.lean').read_text()
    solution=(PAL/'Solution.lean').read_text()
    config=json.loads((PAL/'comparator.json').read_text())
    meta=yaml.safe_load((PAL/'formalization.yaml').read_text())
    mapping=json.loads((ROOT/'checks/theorem-map.json').read_text())
    c,s=signatures(challenge),signatures(solution)
    expected={x.rsplit('.',1)[1] for x in config['theorem_names']}
    assert set(c)==set(s)==expected and c==s
    for entry in mapping['numbered_results']:
        name=entry['target'].rsplit('.',1)[1]
        module=entry['proof_module'].rsplit('.',1)[1]
        source=signatures((ROOT/f'lean/MPPHTwoApprox/{module}.lean').read_text())
        assert c[name]==source[name],name
    assert set(config['theorem_names'])=={x['lean'] for x in meta['alignment']['statements']}
    assert set(config['theorem_names'])=={x['target'] for x in mapping['numbered_results']}
    assert re.findall(r'^import (.+)$',challenge,re.M)==['MPPHTwoApprox.Defs']
    defs=(ROOT/'lean/MPPHTwoApprox/Defs.lean').read_text()
    assert re.findall(r'^import (.+)$',defs,re.M)==['Mathlib']
    checked=[]
    for path in sorted((ROOT/'lean/MPPHTwoApprox').glob('*.lean'))+[PAL/'Solution.lean']:
        assert not BLOCKED.search(stripped(path.read_text())),str(path)
        checked.append(str(path.relative_to(ROOT)))
    assert len(re.findall(r'\bsorry\b',stripped(challenge)))==len(expected)
    jsonschema.validate(meta,json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text()))
    results=json.loads((ROOT/'checks/verification-results.json').read_text())
    assert results['status']=='pass' and results['exact_kernel_budget_checks']==20640
    digest=hashlib.sha256((ROOT/'checks/algorithm.py').read_bytes()).hexdigest()
    assert results['algorithm_sha256']==digest
    paper=(ROOT/'docs/paper.tex').read_text()
    assert len(re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}',paper))==7
    numbered={re.search(r'(?:Proposition|Lemma|Theorem|Corollary) (\d+\.\d+)',x['paper']).group(1)
              for x in mapping['numbered_results']}
    assert numbered=={'2.1','3.1','3.2','3.3','4.1','4.2','4.3'}
    pdf=(ROOT/'docs/paper.pdf').is_file()
    if not allow_missing_pdf:
        assert pdf,'Final package requires paper.pdf'
    report={'status':'pass','targets':len(expected),'numbered_paper_results':7,
            'signature_alignment':'Challenge = Solution = source module (written statements)',
            'independent_challenge':'imports definitions only','metadata_schema':'pass',
            'proved_source_holes_or_extra_axioms':0,'intentional_challenge_stubs':len(expected),
            'checked_sources':checked,'algorithm_results_hash':'pass','pdf_present':pdf,
            'lean_compiled':False,'comparator_run':False,'nanoda_run':False,
            'boundary':'Text/source audit only; elaboration and kernel checking were not performed.'}
    (ROOT/'checks/source-audit.json').write_text(json.dumps(report,indent=2)+'\n')
    return report

def included(path):
    rel=path.relative_to(ROOT)
    if any(p in {'.lake','__pycache__','.git'} for p in rel.parts):return False
    if path.name in {'submission.zip','submission.sha256','submission-manifest.json'}:return False
    return path.suffix not in {'.pyc','.aux','.log','.out','.toc','.fls','.fdb_latexmk'}

def package(allow_missing_pdf=False):
    report=audit(allow_missing_pdf)
    files=sorted(p for p in ROOT.rglob('*') if p.is_file() and included(p))
    manifest={'algorithm':'sha256','files':[{'path':str(p.relative_to(ROOT)),
        'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]}
    manifest_path=ROOT/'submission-manifest.json'
    manifest_path.write_text(json.dumps(manifest,indent=2)+'\n')
    files.append(manifest_path)
    archive=ROOT/'submission.zip'
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(files):
            info=zipfile.ZipInfo(ROOT.name+'/'+str(p.relative_to(ROOT)),(1980,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o644<<16
            z.writestr(info,p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        for p in files:assert z.read(ROOT.name+'/'+str(p.relative_to(ROOT)))==p.read_bytes()
    digest=hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT/'submission.sha256').write_text(digest+'  submission.zip\n')
    print(json.dumps({'audit':report,'archive_files':len(files),'archive_sha256':digest},indent=2))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--allow-missing-pdf',action='store_true')
    package(parser.parse_args().allow_missing_pdf)
