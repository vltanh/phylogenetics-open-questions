#!/usr/bin/env python3
"""Verify the current portable source/evidence inventory and official metadata schema."""
from pathlib import Path
import hashlib,json,subprocess,sys
ROOT=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 import yaml,jsonschema
 record=json.loads((ROOT/'checks/build-repair-verification.json').read_text())
 modules=sorted('SplitTest.'+p.stem for p in (ROOT/'lean/SplitTest').glob('*.lean'))+['SplitTest.Solution']
 imports={line for line in (ROOT/'lean/scripts/Audit.lean').read_text().splitlines() if line.startswith('import all ')}
 assert imports=={'import all '+m for m in modules}, 'Incomplete explicit import-all audit inventory'
 for item in record['source_files']:assert sha(ROOT/item['path'])==item['sha256'],item['path']
 assert sha(ROOT/'checks/source-fidelity.json')==record['fidelity_sha256']
 fidelity=json.loads((ROOT/'checks/source-fidelity.json').read_text())
 for item in fidelity['files']:assert sha(ROOT/item['path'])==item['current_sha256'],item['path']
 for name,digest in record['portable_evidence_sha256'].items():assert sha(ROOT/'checks/integration-evidence'/name)==digest,name
 assert sha(ROOT/'docs/paper.pdf')==record['paper_sha256']
 assert sha(ROOT/'checks/formalization-v0.4.schema.json')==record['schema_sha256']
 cfgPath=next((ROOT/'lean/palomar').glob('*/comparator.json'))
 cfg=json.loads(cfgPath.read_text());both=json.loads((ROOT/'checks/integration-evidence/comparator-both.json').read_text())
 cfg.pop('enable_nanoda',None);kernels=both.pop('external_kernels');assert cfg==both and set(kernels)=={'nanoda','con-ron'}
 metadata=yaml.safe_load(cfgPath.with_name('formalization.yaml').read_text())
 jsonschema.validate(metadata,json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text()))
 assert metadata['status']['sorry_count']==0 and record['catalogue_status']=='Partial'
 print('Current source/fidelity/evidence hashes, original target policy, Partial scope and official v0.4 schema passed.')
if __name__=='__main__':main()
