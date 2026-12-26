#!/usr/bin/env python3
"""Verify complete current source/evidence inventory and official metadata schema."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 import yaml,jsonschema
 r=json.loads((ROOT/'checks/build-repair-verification.json').read_text());f=json.loads((ROOT/'checks/source-fidelity.json').read_text())
 for i in r['source_files']+r.get('extra_source_files',[]):assert sha(ROOT/i['path'])==i['sha256'],i['path']
 for i in f['files']:assert sha(ROOT/i['path'])==i['current_sha256'],i['path']
 for name,key in [('source-fidelity.json','fidelity_sha256'),('target-headers.json','target_headers_sha256'),('source-review.json','source_review_sha256')]:assert sha(ROOT/'checks'/name)==r[key]
 for n,h in r['portable_evidence_sha256'].items():assert sha(ROOT/'checks/integration-evidence'/n)==h,n
 assert sha(ROOT/'docs/paper.pdf')==r['paper_sha256']
 cfgPath=ROOT/'lean/palomar/FastMulRFS/comparator.json';cfg=json.loads(cfgPath.read_text());both=json.loads((ROOT/'checks/integration-evidence/comparator-both.json').read_text());cfg.pop('enable_nanoda',None);kernels=both.pop('external_kernels');assert cfg==both
 assert kernels=={'nanoda':['nanoda_bin'],'con-ron':['con-ron','--verified','--jobs=1','--progress=10s']}
 mods={'FastMulRFS.'+p.stem for p in(ROOT/'lean/FastMulRFS').glob('*.lean')}|{'FastMulRFS.Solution'};imports=re.findall(r'^import all (\S+)$',(ROOT/'lean/scripts/Audit.lean').read_text(),re.M);assert len(imports)==len(mods)==25 and set(imports)==mods and imports==r['whole_library_audit']['explicit_import_all_modules']
 schema=ROOT/'checks/formalization-v0.4.schema.json';assert sha(schema)==r['schema_sha256'];meta=yaml.safe_load(cfgPath.with_name('formalization.yaml').read_text());jsonschema.validate(meta,json.loads(schema.read_text()));assert meta['status']['sorry_count']==0 and r['catalogue_status']=='Partial'
 targets=json.loads((ROOT/'checks/target-headers.json').read_text());assert len(targets)==82
 text=(ROOT/'lean/palomar/FastMulRFS/Challenge.lean').read_text()
 for t in targets:assert t['header']+' := by' in text and hashlib.sha256(t['header'].encode()).hexdigest()==t['current_sha256'],t['lean']
 print('All current source/model/header/evidence hashes, exact 25-module audit inventory, original 82-target policy, verified serial con-ron configuration, Partial scope and official v0.4 schema PASS.')
if __name__=='__main__':main()
