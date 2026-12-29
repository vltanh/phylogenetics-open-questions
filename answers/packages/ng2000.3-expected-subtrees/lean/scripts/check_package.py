#!/usr/bin/env python3
"""Check independent definitions, theorem mappings, proof holes and optional schema.
Usage: python scripts/check_package.py [--schema formalization.schema.json]
"""
from pathlib import Path
import argparse,json,re,subprocess,sys
import yaml
ROOT=Path(__file__).resolve().parent.parent
parser=argparse.ArgumentParser();parser.add_argument('--schema');args=parser.parse_args()
p=ROOT/'palomar/ExpectedSubtrees'
meta=yaml.safe_load((p/'formalization.yaml').read_text());config=json.loads((p/'comparator.json').read_text())
expected=config['theorem_names'];mapped=[x['lean'] for x in meta['alignment']['statements']]
assert len(expected)==12 and len(set(expected))==12
assert sorted(expected)==sorted(mapped),'metadata/config statement mismatch'
challenge=(p/'Challenge.lean').read_text();solution=(p/'Solution.lean').read_text()
for fullname in expected:
 name=fullname.rsplit('.',1)[1]
 pattern=r'(?m)^theorem\s+'+re.escape(name)+r'\b[\s\S]*?:='
 ch=re.findall(pattern,challenge);so=re.findall(pattern,solution)
 assert len(ch)==len(so)==1,(name,'missing or duplicate theorem')
 assert ' '.join(ch[0].split())==' '.join(so[0].split()),(name,'header mismatch')
for path in list((ROOT/'ExpectedSubtrees').glob('*.lean'))+[p/'Solution.lean']:
 # Match actual proof holes or axiom declarations, not the audit prose.
 text=path.read_text()
 assert not re.search(r'\b(?:sorry|admit)\b|(?m:^\s*axiom\s)',text),f'proof hole/axiom: {path}'
assert len(re.findall(r'\bsorry\b',challenge))==12
subprocess.run([sys.executable,str(ROOT/'scripts/sync_challenge_defs.py'),'--check'],check=True)
if args.schema:
 import jsonschema
 jsonschema.validate(meta,json.loads(Path(args.schema).read_text()))
 print('PASS: formalization.yaml v0.4 schema')
print('PASS: 12 exact Challenge/Solution headers and metadata mappings; no library/Solution proof holes')
