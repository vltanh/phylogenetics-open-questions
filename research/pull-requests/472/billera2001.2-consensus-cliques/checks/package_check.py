"""Source-only alignment and deterministic archive/metadata validation; no Lean compiler."""
from pathlib import Path
from hashlib import sha256
import re,json,zipfile,subprocess,sys
import yaml,jsonschema
ROOT=Path(__file__).resolve().parents[1]

def main():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_palomar.py'),'--check'],check=True)
    comparator=json.loads((ROOT/'lean/palomar/ConsensusCliques/comparator.json').read_text())
    assert len(comparator['theorem_names'])==28
    assert comparator['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    challenge=(ROOT/'lean/palomar/ConsensusCliques/Challenge.lean').read_text()
    assert len(re.findall(r'^  sorry$',challenge,re.M))==28
    sol=(ROOT/'lean/palomar/ConsensusCliques/Solution.lean').read_text()
    assert re.findall(r'^import (.+)$',sol,re.M)==['Mathlib']
    for p in list((ROOT/'lean/ConsensusCliques').glob('*.lean'))+[ROOT/'lean/palomar/ConsensusCliques/Solution.lean']:
        source=p.read_text()
        source=re.sub(r'/-.*?-/', '',source,flags=re.S)
        source=re.sub(r'--.*', '',source)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',source),p
    meta=yaml.safe_load((ROOT/'lean/palomar/ConsensusCliques/formalization.yaml').read_text())
    assert meta['version']=='v0.4'
    assert set(['project','sources','automation','review'])<=set(meta)
    assert meta['alignment']['target_count']==28
    schema=ROOT/'verification/formalization-v0.4.schema.json'
    if schema.is_file():jsonschema.validate(meta,json.loads(schema.read_text()))
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert any(p['name']=='mathlib' and p['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8' for p in manifest['packages'])
    assert (ROOT/'docs/paper.pdf').read_bytes()[:5]==b'%PDF-'
    records={}
    for s in (ROOT/'MANIFEST.sha256').read_text().splitlines():
        digest,path=s.split('  ',1)
        assert sha256((ROOT/path).read_bytes()).hexdigest()==digest,path
        records[ROOT.name+'/'+path]=(ROOT/path).read_bytes()
    records[ROOT.name+'/MANIFEST.sha256']=(ROOT/'MANIFEST.sha256').read_bytes()
    with zipfile.ZipFile(ROOT/'submission.zip') as z:
        assert set(z.namelist())==set(records)
        for name,blob in records.items():assert z.read(name)==blob,name
    digest,name=(ROOT/'submission.zip.sha256').read_text().strip().split('  ')
    assert name=='submission.zip' and sha256((ROOT/'submission.zip').read_bytes()).hexdigest()==digest
    print(json.dumps({'status':'PASS','lean_compiled':False,'targets':28,'archive_members':len(records),'sha256':digest}))

if __name__=='__main__':main()
