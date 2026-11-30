#!/usr/bin/env python3
"""Build or byte-check the deterministic one-question submission archive."""
from pathlib import Path
import argparse,hashlib,json,zipfile
ROOT=Path(__file__).resolve().parents[1]
GENERATED={'submission.zip','submission.sha256','MANIFEST.sha256','SUBMISSION.json'}
SKIP_SUFFIX={'.aux','.log','.out','.fls','.fdb_latexmk','.gz','.pyc'}

def digest(data):return hashlib.sha256(data).hexdigest()
def payload():
    out={}
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file():continue
        rel=p.relative_to(ROOT)
        if rel.as_posix() in GENERATED:continue
        if any(x in {'.lake','__pycache__','.git'} for x in rel.parts):continue
        if p.suffix in SKIP_SUFFIX:continue
        if p.is_symlink():raise ValueError('No symlink payloads: '+str(rel))
        out[rel.as_posix()]=p.read_bytes()
    return out

def manifest(files):return ''.join(digest(data)+'  '+name+'\n' for name,data in files.items()).encode()
def metadata(sha,n):
    return {'format':'prepared-palomar-package-v1','question':'matsen2008.1','status':'Partial',
      'scoped_result':'Claimed','verification':'source-reviewed uncompiled Lean draft',
      'prepared_date':'2026-11-29','archive':'submission.zip','sha256':sha,'payload_files':n,
      'archive_root':ROOT.name,'project_path':ROOT.name+'/lean',
      'comparator_config':'palomar/BoundedCFN/comparator.json',
      'metadata':'palomar/BoundedCFN/formalization.yaml','paper':'docs/paper.pdf',
      'selected_targets':14,'paper_pages':6,'submitted':False,
      'lean_compilation_kernel_comparator_nanoda':'not run'}

def build():
    files=payload();man=manifest(files);arc=ROOT/'submission.zip'
    with zipfile.ZipFile(arc,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in {**files,'MANIFEST.sha256':man}.items():
            info=zipfile.ZipInfo(ROOT.name+'/'+name,date_time=(2026,11,29,0,0,0))
            info.create_system=3;info.external_attr=0o100644<<16
            info.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(info,data,compresslevel=9)
    sha=digest(arc.read_bytes())
    (ROOT/'MANIFEST.sha256').write_bytes(man)
    (ROOT/'submission.sha256').write_text(sha+'  submission.zip\n')
    (ROOT/'SUBMISSION.json').write_text(json.dumps(metadata(sha,len(files)),indent=2)+'\n')
    return check()

def check():
    files=payload();man=manifest(files);arc=ROOT/'submission.zip';sha=digest(arc.read_bytes())
    with zipfile.ZipFile(arc) as z:
        expected={ROOT.name+'/'+name:data for name,data in files.items()}
        expected[ROOT.name+'/MANIFEST.sha256']=man
        assert z.namelist()==list(expected),'Archive inventory or order differs'
        for name,data in expected.items():assert z.read(name)==data,'Changed payload: '+name
        assert z.testzip() is None
    assert (ROOT/'MANIFEST.sha256').read_bytes()==man
    assert (ROOT/'submission.sha256').read_text()==sha+'  submission.zip\n'
    assert json.loads((ROOT/'SUBMISSION.json').read_text())==metadata(sha,len(files))
    return {'status':'passed','archive':'submission.zip','sha256':sha,
      'payload_files':len(files),'zip_entries':len(files)+1,'bytes':arc.stat().st_size,
      'all_payload_bytes_and_manifest_match':True}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--check',action='store_true');a=p.parse_args()
    print(json.dumps(check() if a.check else build(),indent=2))
