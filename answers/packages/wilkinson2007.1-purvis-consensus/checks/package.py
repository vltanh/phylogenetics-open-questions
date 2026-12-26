#!/usr/bin/env python3
"""Validate source interfaces and metadata, then create a deterministic payload.
This script does not run Lean, Nanoda, or the Palomar comparator.
"""
from pathlib import Path
import argparse, hashlib, io, json, re, subprocess, sys, zipfile
import jsonschema, yaml
ROOT=Path(__file__).resolve().parents[1]
SUB=ROOT/'submission'


def lean_code(text):
    # Nested block comments and line comments, for source-token checks only.
    out=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i): depth+=1;i+=2
        elif depth and text.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif text.startswith('--',i):
            e=text.find('\n',i);i=len(text) if e<0 else e
        else:out.append(text[i]);i+=1
    assert depth==0
    return ''.join(out)


def validate():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_palomar.py'),'--check'],check=True)
    pal=ROOT/'lean/palomar/PurvisConsensus'
    metadata=yaml.safe_load((pal/'formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata,schema)
    config=json.loads((pal/'comparator.json').read_text())
    solution=lean_code((pal/'Solution.lean').read_text())
    library='\n'.join(lean_code(p.read_text()) for p in (ROOT/'lean/PurvisConsensus').glob('*.lean'))
    for code in (solution,library):
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',code)
    challenge=lean_code((pal/'Challenge.lean').read_text())
    assert len(re.findall(r'\bsorry\b',challenge))==len(config['theorem_names'])==10
    assert {x['lean'] for x in metadata['alignment']['statements']}==set(config['theorem_names'])
    for name in config['theorem_names']:
        short=name.rsplit('.',1)[1]
        assert re.search(r'^theorem '+short+r'\b',solution,re.M)
        assert re.search(r'^theorem '+short+r'\b',challenge,re.M)
    assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    return {'schema_v0_4':'PASS','challenge_solution_sync':'PASS','aligned_target_count':10,
            'library_source_holes':0,'solution_source_holes':0,'custom_axiom_declarations':0,
            'intentional_challenge_holes':10,'lean_compilation':'NOT RUN',
            'palomar_comparator':'NOT RUN','nanoda':'NOT RUN'}


def payload_paths():
    excluded={'palomar-submission.zip','payload-manifest.json'}
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
        and p.name not in excluded and not any(x in p.parts for x in ('__pycache__','.lake'))
        and p.suffix not in {'.pyc','.aux','.log','.out'}
        and p.name!='texput.log')


def build(check=False):
    report=json.dumps(validate(),indent=2)+'\n'
    dest=ROOT/'checks/package-report.json'
    if check: assert dest.read_text()==report
    else:dest.write_text(report)
    files=payload_paths()
    manifest=json.dumps({str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in files},indent=2,sort_keys=True)+'\n'
    mf=SUB/'payload-manifest.json'
    if check:assert mf.read_text()==manifest
    else:mf.write_text(manifest)
    files.append(mf)
    output=io.BytesIO()
    with zipfile.ZipFile(output,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(files):
            info=zipfile.ZipInfo(ROOT.name+'/'+str(p.relative_to(ROOT)),(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o644<<16
            z.writestr(info,p.read_bytes())
    archive=SUB/'palomar-submission.zip'
    if check:assert archive.read_bytes()==output.getvalue()
    else:archive.write_bytes(output.getvalue())
    print(report.strip())
    print('Payload files:',len(files),'Archive SHA-256:',hashlib.sha256(output.getvalue()).hexdigest())

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');build(p.parse_args().check)
