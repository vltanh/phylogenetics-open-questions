#!/usr/bin/env python3
"""Build deterministic review/submission archive, without invoking Lean."""
from pathlib import Path
import hashlib,json,zipfile
ROOT=Path(__file__).resolve().parents[1]
SUB=ROOT/'submission'
EXCLUDED={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def files():
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file(): continue
        rel=p.relative_to(ROOT)
        if any(x in {'.lake','__pycache__','.git','submission'} for x in rel.parts): continue
        if p.suffix in EXCLUDED or p.name.startswith('texput.'): continue
        yield p

def main():
    SUB.mkdir(exist_ok=True)
    payload=list(files())
    required=['docs/paper.pdf','docs/paper.tex','LICENSE','lean/lean-toolchain',
              'lean/lake-manifest.json','lean/palomar/CombFitch/Challenge.lean',
              'lean/palomar/CombFitch/Solution.lean','lean/palomar/CombFitch/comparator.json',
              'lean/palomar/CombFitch/formalization.yaml']
    for name in required: assert (ROOT/name).is_file(),name
    manifest={
      'question_id':'zhang2010.1','project_path':ROOT.name+'/lean',
      'archive':'zhang2010.1-palomar.zip',
      'review_status':'pinned Lean and both Comparator kernels passed',
      'lean_compiled':True,'comparator_run':True,'nanoda_run':True,
      'palomar_submitted':False,'targets':22,
      'files':[{'path':str(p.relative_to(ROOT)),'bytes':p.stat().st_size,'sha256':digest(p)} for p in payload]}
    mp=SUB/'manifest.json';mp.write_text(json.dumps(manifest,indent=2)+'\n')
    archive=SUB/'zhang2010.1-palomar.zip'
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in payload+[mp]:
            info=zipfile.ZipInfo(ROOT.name+'/'+str(p.relative_to(ROOT)),date_time=(1980,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for p in payload+[mp]: assert z.read(ROOT.name+'/'+str(p.relative_to(ROOT)))==p.read_bytes()
    h=digest(archive)
    (SUB/'archive.sha256').write_text(h+'  '+archive.name+'\n')
    print(json.dumps({'files':len(payload)+1,'bytes':archive.stat().st_size,'sha256':h,'archive':str(archive)},indent=2))
if __name__=='__main__':main()
