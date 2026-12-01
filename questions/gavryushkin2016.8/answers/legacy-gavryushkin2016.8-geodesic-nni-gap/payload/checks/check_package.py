"""Independent metadata, pin, target-map and source-replay checks; no Lean run."""
from pathlib import Path
import importlib.util,json,re
import yaml,jsonschema

ROOT=Path(__file__).resolve().parents[1]

def check():
    spec=importlib.util.spec_from_file_location('sync_gap',ROOT/'lean/scripts/sync_targets.py')
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    solution,challenge,entries=mod.outputs();folder=ROOT/'lean/palomar/GeodesicNNIGap'
    assert (folder/'Solution.lean').read_text()==solution
    assert (folder/'Challenge.lean').read_text()==challenge
    names=['GeodesicNNIGapChallenge.'+e['name'] for e in entries]
    config=json.loads((folder/'comparator.json').read_text())
    assert config['theorem_names']==names
    assert [e['signature'] for e in mod.targets(challenge)]==[e['signature'] for e in entries]
    assert challenge.count('  sorry')==len(entries)
    assert not re.search(r'\b(sorry|admit)\b',solution)
    assert not re.search(r'(?m)^\s*axiom\s',solution)
    assert re.findall(r'(?m)^import (.*)$',solution)==['Mathlib']
    assert re.findall(r'(?m)^import (.*)$',challenge)==['Mathlib']
    for p in (ROOT/'lean/GeodesicNNIGap').glob('*.lean'):
        text=p.read_text()
        assert not re.search(r'\b(sorry|admit)\b',text)
        assert not re.search(r'(?m)^\s*axiom\s',text)
    mapping=json.loads((ROOT/'checks/statement-map.json').read_text())
    assert [e['lean'] for e in mapping]==names
    meta=yaml.safe_load((folder/'formalization.yaml').read_text())
    jsonschema.validate(meta,json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text()))
    assert [e['lean'] for e in meta['alignment']['statements']]==names
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name']=='GeodesicNNIGap'
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert mathlib['inputRev']=='v4.37.0-rc1'
    assert set(e['source'] for e in mapping)=={'Lemma 1','Theorem 2','Theorem 3','Lemma 4','Theorem 5','Theorem 6','Theorem 7'}
    return {'theorem_targets':len(entries),'source_replay':'PASS','target_signatures':'PASS','metadata_schema':'PASS','dependency_pins':'PASS'}

if __name__=='__main__':print(json.dumps(check(),indent=2))
