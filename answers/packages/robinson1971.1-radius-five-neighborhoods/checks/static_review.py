#!/usr/bin/env python3
"""Packaging/source checks only; no Lean parsing, elaboration or kernel checks."""
from pathlib import Path
import hashlib,json,re,sys
import yaml,jsonschema
B=Path(__file__).resolve().parents[1];L=B/'lean'

def headers(text):
    return {m.group(1):' '.join(m.group(0)[:-2].split()) for m in re.finditer(r'^theorem\s+(\w+)([\s\S]*?)\s*:=',text,re.M)}

def uncomment(s):
    # Project comments are nonnested. Remove comments before admission checks.
    return re.sub(r'/\-[\s\S]*?\-/', '', re.sub(r'--[^\n]*','',s))

def main():
    data=json.loads((L/'scripts/targets.json').read_text())
    expected={t['name'] for t in data}
    actual={}
    for p in (L/'NNINeighborhoods').glob('*.lean'):
        actual.update(headers(p.read_text()))
        assert not re.search(r'\b(sorry|admit)\b|^\s*(axiom|unsafe\s+def)\b',uncomment(p.read_text()),re.M),p
    assert set(actual)==expected,(set(actual)-expected,expected-set(actual))
    ch=(L/'palomar/NNINeighborhoods/Challenge.lean').read_text();so=(L/'palomar/NNINeighborhoods/Solution.lean').read_text()
    assert headers(ch)==actual==headers(so)
    assert len(re.findall(r'\bsorry\b',uncomment(ch)))==len(expected)
    assert not re.search(r'\b(sorry|admit)\b|^\s*axiom\b',uncomment(so),re.M)
    pending=re.findall(r'^import (NNINeighborhoods\.\w+)',ch,re.M);seen=set()
    while pending:
        module=pending.pop()
        if module in seen:continue
        seen.add(module);p=L/Path(*module.split('.')).with_suffix('.lean');text=p.read_text()
        assert not re.search(r'^\s*(theorem|lemma)\s',uncomment(text),re.M),f'Challenge imports proof module {module}'
        pending+=re.findall(r'^import (NNINeighborhoods\.\w+)',text,re.M)
    comp=json.loads((L/'palomar/NNINeighborhoods/comparator.json').read_text())
    assert set(comp['theorem_names'])=={'NNINeighborhoodsChallenge.'+n for n in expected}
    assert json.loads((L/'lake-manifest.json').read_text())['name']=='NNINeighborhoods'
    meta=yaml.safe_load((L/'palomar/NNINeighborhoods/formalization.yaml').read_text())
    schema=json.loads((B/'checks/formalization.v0.4.schema.json').read_text());jsonschema.validate(meta,schema)
    assert set(x['lean'] for x in meta['alignment']['statements'])==set(comp['theorem_names'])
    assert (B/'docs/paper.pdf').read_bytes().startswith(b'%PDF')
    result={'status':'passed','synchronized_targets':len(expected),'challenge_holes':len(expected),'proof_source_admissions':0,'custom_axioms':0,'challenge_imports_definitions_data_only':True,'metadata_schema':'official v0.4','lean_elaboration':'not run','kernel_check':'not run'}
    (B/'checks/static-results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
