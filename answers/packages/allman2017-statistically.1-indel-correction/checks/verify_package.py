#!/usr/bin/env python3
"""Verify portable source, exhaustive-audit inventory and official metadata schema."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 import yaml,jsonschema
 r=json.loads((ROOT/'checks/build-repair-verification.json').read_text());f=json.loads((ROOT/'checks/source-fidelity.json').read_text())
 for i in r['source_files']:assert sha(ROOT/i['path'])==i['sha256'],i['path']
 for i in f['files']:assert sha(ROOT/i['path'])==i['current_sha256'],i['path']
 assert sha(ROOT/'checks/source-fidelity.json')==r['fidelity_sha256']
 for n,h in r['portable_evidence_sha256'].items():assert sha(ROOT/'checks/integration-evidence'/n)==h,n
 assert sha(ROOT/'docs/paper.pdf')==r['paper_sha256']
 cfgPath=ROOT/'lean/palomar/IndelMoments/comparator.json';cfg=json.loads(cfgPath.read_text());both=json.loads((ROOT/'checks/integration-evidence/comparator-both.json').read_text());cfg.pop('enable_nanoda',None);kernels=both.pop('external_kernels');assert cfg==both and set(kernels)=={'nanoda','con-ron'}
 modules={'IndelMoments.'+p.stem for p in(ROOT/'lean/IndelMoments').glob('*.lean')}|{'IndelMoments.Solution'};imports=re.findall(r'^import all (\S+)$',(ROOT/'lean/scripts/Audit.lean').read_text(),re.M);assert len(imports)==len(modules)and set(imports)==modules
 schema=cfgPath.with_name('formalization-v0.4.schema.json');assert sha(schema)==r['schema_sha256'];meta=yaml.safe_load(cfgPath.with_name('formalization.yaml').read_text());jsonschema.validate(meta,json.loads(schema.read_text()));assert meta['status']['sorry_count']==0 and r['catalogue_status']=='Partial'
 print('Current sources/evidence/fidelity hashes, exact all-module audit imports, original target policy, Partial scope and official v0.4 schema PASS.')
if __name__=='__main__':main()
