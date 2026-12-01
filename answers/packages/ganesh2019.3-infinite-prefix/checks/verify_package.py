#!/usr/bin/env python3
"""Static submission consistency checks. Does not invoke Lean or Comparator."""
from pathlib import Path
import hashlib
import json
import re
import tomllib
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
PIN = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'

def strip_comments(text):
    out=[]
    depth=0
    i=0
    while i<len(text):
        if text[i:i+2]=='/-':
            depth+=1
            i+=2
        elif depth and text[i:i+2]=='-/':
            depth-=1
            i+=2
        elif not depth and text[i:i+2]=='--':
            e=text.find('\n',i)
            i=len(text) if e<0 else e
        else:
            if not depth:
                out.append(text[i])
            i+=1
    assert depth==0, 'Unterminated block comment'
    return ''.join(out)

def header(text, name):
    pattern=r'(?m)^(?:theorem|lemma)\s+'+re.escape(name)+r'\b'
    matches=list(re.finditer(pattern,text))
    assert len(matches)==1, (name,len(matches))
    start=matches[0].start()
    end=text.index(':= by',start)
    return text[start:end].strip()

def main():
    configs=list((ROOT/'lean'/'palomar').glob('*/comparator.json'))
    assert len(configs)==1
    dest=configs[0].parent
    config=json.loads(configs[0].read_text())
    challenge=(dest/'Challenge.lean').read_text()
    solution=(dest/'Solution.lean').read_text()
    assert re.findall(r'(?m)^import (.+)$',challenge)==['Mathlib']
    targets=config['theorem_names']
    assert targets and len(targets)==len(set(targets))
    for name in targets:
        short=name.rsplit('.',1)[1]
        assert header(challenge,short)==header(solution,short), name
    assert len(re.findall(r'\bsorry\b',strip_comments(challenge)))==len(targets)
    sources=sorted((ROOT/'lean').rglob('*.lean'))
    checked=[]
    for p in sources:
        if p.name=='Challenge.lean':
            continue
        code=strip_comments(p.read_text())
        assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',code), p
        checked.append(dict(path=p.relative_to(ROOT).as_posix(),sha256=hashlib.sha256(p.read_bytes()).hexdigest()))
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=[p for p in manifest['packages'] if p['name']=='mathlib']
    assert len(mathlib)==1 and mathlib[0]['rev']==PIN
    toolchain=(ROOT/'lean/lean-toolchain').read_text().strip()
    assert toolchain=='leanprover/lean4:v4.37.0-rc1'
    lake=tomllib.loads((ROOT/'lean/lakefile.toml').read_text())
    assert lake['leanOptions']['autoImplicit'] is False
    palomar=[lib for lib in lake['lean_lib'] if lib['name']=='Palomar'][0]
    assert palomar['srcDir']=='palomar'
    assert set(palomar['roots'])=={config['challenge_module'],config['solution_module']}
    meta=yaml.safe_load((dest/'formalization.yaml').read_text())
    schema=json.loads((dest/'formalization.schema.json').read_text())
    jsonschema.validate(meta,schema)
    assert [r['declaration'] for r in meta['status']['main_results']]==targets
    assert meta['status']['sorry_count']==0
    pdf=ROOT/'docs/paper.pdf'
    assert pdf.read_bytes().startswith(b'%PDF-')
    for name in ['README.md','RESEARCH.md','COVERAGE.md','SELECTION.md','LICENSE','PALOMAR.md']:
        assert (ROOT/name).is_file(),name
    report=dict(status='passed',kind='static-source-and-package-check',question_directory=ROOT.name,
                targets=len(targets),intentional_challenge_holes=len(targets),
                proof_development_admissions=0,custom_axiom_declarations=0,
                theorem_headers_identical=True,metadata_schema='v0.4',
                metadata_valid=True,lean_toolchain=toolchain,mathlib_commit=PIN,
                lean_compiled=False,kernel_verified=False,comparator_run=False,nanoda_run=False,
                external_submission=False,pdf_sha256=hashlib.sha256(pdf.read_bytes()).hexdigest(),
                tex_sha256=hashlib.sha256((ROOT/'docs/paper.tex').read_bytes()).hexdigest(),
                checked_source_hashes=checked)
    (ROOT/'checks/package_report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='checked_source_hashes'},indent=2))

if __name__=='__main__':
    main()
