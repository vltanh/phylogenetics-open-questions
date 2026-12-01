#!/usr/bin/env python3
"""Source-only package audit. This deliberately does not invoke Lean."""
from pathlib import Path
import argparse, json, re, subprocess, sys
ROOT=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser();p.add_argument('--schema',type=Path);args=p.parse_args()
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_interfaces.py'),'--check'],check=True)
P=ROOT/'lean/palomar/ConsistentScan';config=json.loads((P/'comparator.json').read_text())
challenge=(P/'Challenge.lean').read_text();solution=(P/'Solution.lean').read_text()
assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
assert 'import ConsistentScan.Challenge' not in solution
assert len(config['definition_names']) >= 30
assert len(config['definition_names']) == len(set(config['definition_names']))
for name in config['definition_names']:
    short=name.removeprefix('ConsistentScan.')
    assert re.search(r'^(?:noncomputable )?(?:def|abbrev) '+re.escape(short)+r'\b',challenge,re.M),name
assert len(re.findall(r'\bsorry\b',challenge))==len(config['theorem_names'])
for f in list((ROOT/'lean/ConsistentScan').glob('*.lean'))+[P/'Solution.lean']:
    s=f.read_text()
    assert not re.search(r'\b(?:sorry|admit)\b',s),f
    assert not re.search(r'^\s*(?:private\s+)?axiom\s',s,re.M),f
meta=json.loads((P/'formalization.yaml').read_text()) # JSON is valid YAML 1.2.
assert meta['version']=='v0.4'
assert meta['automation']['methods'][0]['models']==['OpenAI ChatGPT']
assert len(meta['alignment']['statements'])==len(config['theorem_names'])
if args.schema:
    import jsonschema
    jsonschema.validate(meta,json.loads(args.schema.read_text()))
assert json.loads((ROOT/'lean/lake-manifest.json').read_text())['name']=='ConsistentScan'
assert 'v4.37.0-rc1' in (ROOT/'lean/lean-toolchain').read_text()
assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
assert (ROOT/'docs/paper.tex').stat().st_size>10000
print(f'Source audit passed: {len(config["theorem_names"])} targets; independent Challenge; no proof holes/custom axioms; metadata'+(' schema-valid' if args.schema else ' checked')+'.')
print('Lean compilation, kernel axiom queries, Comparator, and NanoDa remain unrun.')
