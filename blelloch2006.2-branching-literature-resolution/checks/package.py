#!/usr/bin/env python3
"""Static source audit and deterministic packaging; does not invoke Lean."""
import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / 'lean/palomar/BranchingTradeoff'
BLOCKED = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe)\b')


def strip_comments(text):
    text = re.sub(r'/\-[\s\S]*?\-/', '', text)
    return re.sub(r'--[^\n]*', '', text)


def signatures(text):
    return {m.group(1): ' '.join(m.group(2).split()) for m in re.finditer(
        r'\btheorem\s+(\w+)\b([\s\S]*?)\s*:=\s*by', strip_comments(text))}


def audit(allow_missing_pdf=False):
    challenge = (PAL / 'Challenge.lean').read_text()
    solution = (PAL / 'Solution.lean').read_text()
    main = (ROOT / 'lean/BranchingTradeoff/Main.lean').read_text()
    defs = (ROOT / 'lean/BranchingTradeoff/Defs.lean').read_text()
    config = json.loads((PAL / 'comparator.json').read_text())
    meta = yaml.safe_load((PAL / 'formalization.yaml').read_text())
    c, s, m = signatures(challenge), signatures(solution), signatures(main)
    expected = {x.rsplit('.', 1)[1] for x in config['theorem_names']}
    assert set(c) == set(s) == expected
    assert c == s
    for name in expected:
        assert c[name] == m[name], name
    assert set(config['theorem_names']) == {
        x['lean'] for x in meta['alignment']['statements']}
    assert re.findall(r'^import (.+)$', challenge, flags=re.M) == ['BranchingTradeoff.Defs']
    assert re.findall(r'^import (.+)$', defs, flags=re.M) == ['Mathlib']
    for path in [ROOT/'lean/BranchingTradeoff/Defs.lean',
                 ROOT/'lean/BranchingTradeoff/Main.lean', PAL/'Solution.lean']:
        assert not BLOCKED.search(strip_comments(path.read_text())), path
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == len(expected)
    schema_path = ROOT / 'checks/formalization-v0.4.schema.json'
    schema_status = 'not run: official schema not present'
    if schema_path.exists():
        import jsonschema
        jsonschema.validate(meta, json.loads(schema_path.read_text()))
        schema_status = 'pass'
    pdf_present = (ROOT/'docs/paper.pdf').is_file()
    if not allow_missing_pdf:
        assert pdf_present, 'Final archive requires docs/paper.pdf'
    report = {'status':'pass', 'targets':len(expected),
              'signature_alignment':'Main = Challenge = Solution',
              'independent_challenge':'definition-only import',
              'proved_source_holes_or_new_axioms':0,
              'metadata_schema':schema_status, 'pdf_present':pdf_present,
              'lean_compiled':False, 'comparator_run':False, 'nanoda_run':False}
    (ROOT/'checks/source-audit.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


def included(path):
    rel=path.relative_to(ROOT)
    if any(part in {'.lake','__pycache__','.git'} for part in rel.parts):
        return False
    if path.name in {'submission.zip','submission.sha256','submission-manifest.json'}:
        return False
    return path.suffix not in {'.pyc','.aux','.log','.out','.toc','.fdb_latexmk','.fls'}


def package(allow_missing_pdf=False):
    report=audit(allow_missing_pdf)
    files=sorted(p for p in ROOT.rglob('*') if p.is_file() and included(p))
    manifest={'algorithm':'sha256','files':[
        {'path':str(p.relative_to(ROOT)),'bytes':p.stat().st_size,
         'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]}
    mp=ROOT/'submission-manifest.json'
    mp.write_text(json.dumps(manifest,indent=2)+'\n')
    files.append(mp)
    archive=ROOT/'submission.zip'
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(files):
            info=zipfile.ZipInfo(ROOT.name+'/'+str(p.relative_to(ROOT)),(1980,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o644 << 16
            z.writestr(info,p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        for p in files:
            assert z.read(ROOT.name+'/'+str(p.relative_to(ROOT)))==p.read_bytes()
    digest=hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT/'submission.sha256').write_text(digest+'  submission.zip\n')
    print(json.dumps({'audit':report,'files':len(files),'archive_sha256':digest},indent=2))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--allow-missing-pdf',action='store_true')
    args=parser.parse_args()
    package(args.allow_missing_pdf)
