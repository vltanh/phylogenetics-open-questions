#!/usr/bin/env python3
"""Check portable source hashes, target policy, schema and synchronized definitions."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
ROOT=Path(__file__).resolve().parents[1]
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def main():
 record=json.loads((ROOT/'checks/build-repair-verification.json').read_text())
 assert record['pinned_build']['original_targets']==12
 for entry in record['source_files']:
  assert sha(ROOT/entry['path'])==entry['sha256'],entry['path']
 assert sha(ROOT/record['fidelity_report'])==record['fidelity_sha256']
 for name,digest in record['portable_evidence_sha256'].items():
  assert sha(ROOT/'checks/integration-evidence'/name)==digest,name
 assert sha(ROOT/'docs/paper.pdf')==record['paper_sha256']
 assert sha(ROOT/'checks/formalization-v0.4.schema.json')==record['metadata_schema_sha256']
 base=json.loads((ROOT/'lean/palomar/SiteConsistency/comparator.json').read_text())
 both=json.loads((ROOT/'checks/integration-evidence/comparator-both.json').read_text())
 base.pop('enable_nanoda',None);kernels=both.pop('external_kernels')
 assert base==both and set(kernels)=={'nanoda','con-ron'}
 assert base['permitted_axioms']==['propext','Quot.sound','Classical.choice']
 subprocess.run([sys.executable,'scripts/sync_challenge_defs.py','--check'],cwd=ROOT/'lean',check=True)
 # Check proof-bearing files after removing comments, retaining Challenge placeholders.
 for path in (ROOT/'lean/SiteConsistency').glob('*.lean'):
  text=path.read_text();text=re.sub(r'/\-.*?\-/','',text,flags=re.S);text=re.sub(r'--[^\n]*','',text)
  assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|implemented_by|unsafe|axiom)\b',text),path
 try:
  import yaml,jsonschema
 except ImportError:
  raise SystemExit('Schema validation requires PyYAML and jsonschema.')
 metadata=yaml.safe_load((ROOT/'lean/palomar/SiteConsistency/formalization.yaml').read_text())
 jsonschema.validate(metadata,json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text()))
 assert metadata['status']['sorry_count']==0
 print('Source hashes, all original targets and checker policy, shared definitions, proof-hole scan and official v0.4 metadata schema passed.')
if __name__=='__main__':main()
