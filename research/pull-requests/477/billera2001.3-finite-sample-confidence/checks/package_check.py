#!/usr/bin/env python3
"""Check source metadata and ZIP without compiling Lean."""
from pathlib import Path
import json,zipfile,hashlib,re,subprocess,sys
import yaml
ROOT=Path(__file__).resolve().parents[1]

def sha(x):return hashlib.sha256(x).hexdigest()

def main():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_submission.py'),'--check'],check=True)
    comp=json.loads((ROOT/'lean/palomar/BHVConfidence/comparator.json').read_text())
    assert len(comp['theorem_names'])==22
    assert comp['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    solution=(ROOT/'lean/palomar/BHVConfidence/Solution.lean').read_text()
    assert re.findall(r'^import (.*)$',solution,re.M)==['Mathlib']
    for f in list((ROOT/'lean/BHVConfidence').glob('*.lean'))+[ROOT/'lean/palomar/BHVConfidence/Solution.lean']:
        source=re.sub(r'/-.*?-/','',f.read_text(),flags=re.S)
        source=re.sub(r'--.*','',source)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',source),f
    metadata=yaml.safe_load((ROOT/'lean/palomar/BHVConfidence/formalization.yaml').read_text())
    assert metadata['version']=='v0.4'
    assert metadata['project']['license']=='Apache-2.0'
    assert metadata['sources'] and metadata['automation']['methods'] and metadata['review']['status']
    assert metadata['alignment']['target_count']==len(comp['theorem_names'])
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert next(x for x in manifest['packages'] if x['name']=='mathlib')['rev']== '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    import subprocess as sp
    pages=sp.run(['pdfinfo',str(ROOT/'docs/paper.pdf')],capture_output=True,text=True,check=True).stdout
    assert 'Pages:           6' in pages
    entries={}
    for line in (ROOT/'MANIFEST.sha256').read_text().splitlines():
        digest,rel=line.split('  ',1)
        assert sha((ROOT/rel).read_bytes())==digest,rel
        entries[rel]=digest
    with zipfile.ZipFile(ROOT/'submission.zip') as z:
        filenames=set(z.namelist());expected={ROOT.name+'/'+p for p in entries}|{ROOT.name+'/MANIFEST.sha256'}
        assert filenames==expected,(filenames-expected,expected-filenames)
        for name in expected: assert z.read(name)==(ROOT/name.removeprefix(ROOT.name+'/')).read_bytes(),name
    digest,name=(ROOT/'submission.zip.sha256').read_text().split()
    assert name=='submission.zip' and sha((ROOT/'submission.zip').read_bytes())==digest
    print(json.dumps({'targets':len(comp['theorem_names']),'payload_files':len(entries),'paper_pages':6,
                      'lean_compiled':False,'source_and_archive':'PASS'},indent=2))
if __name__=='__main__':main()
