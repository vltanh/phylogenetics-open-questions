#!/usr/bin/env python3
"""Build deterministic Palomar-ready source/paper archive, verify every member."""
from pathlib import Path
import hashlib,json,zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLPARTS={'rendered','pdf-qa','__pycache__','.lake'}
EXCLNAMES={'submission.zip','submission.sha256','MANIFEST.json','contact.png'}
EXCLSUFFIX={'.aux','.log','.out','.toc','.fls','.fdb_latexmk','.synctex.gz','.pyc'}
def eligible(p):
    return p.is_file() and not any(x in EXCLPARTS for x in p.relative_to(ROOT).parts) and p.name not in EXCLNAMES and not any(p.name.endswith(x) for x in EXCLSUFFIX)
def sh(b):return hashlib.sha256(b).hexdigest()
def main():
    files=sorted((p for p in ROOT.rglob('*') if eligible(p)),key=lambda p:p.relative_to(ROOT).as_posix())
    manifest={'format':1,'name':ROOT.name,'research_status':'Claimed','formal_status':'Partial: pinned Lean build and axiom audit passed for conditional targets','files':[
        {'path':p.relative_to(ROOT).as_posix(),'size_bytes':p.stat().st_size,'sha256':sh(p.read_bytes())} for p in files]}
    (ROOT/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    files.append(ROOT/'MANIFEST.json')
    with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in files:
            name=ROOT.name+'/'+p.relative_to(ROOT).as_posix()
            info=zipfile.ZipInfo(name,date_time=(2026,11,30,0,0,0))
            info.create_system=3;info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(info,p.read_bytes())
    with zipfile.ZipFile(ROOT/'submission.zip') as z:
        assert z.testzip() is None
        for p in files:assert z.read(ROOT.name+'/'+p.relative_to(ROOT).as_posix())==p.read_bytes()
    digest=sh((ROOT/'submission.zip').read_bytes())
    (ROOT/'submission.sha256').write_text(digest+'  submission.zip\n')
    print('Verified package,',len(files),'files, SHA256=',digest)
if __name__=='__main__':main()
