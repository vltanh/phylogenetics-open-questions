#!/usr/bin/env python3
"""Audit source contracts and official metadata schema without invoking Lean."""
from pathlib import Path
import json,re,subprocess,sys

ROOT=Path(__file__).resolve().parents[1]

def without_comments(text):
    out=[];i=depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2
        elif depth and text.startswith('-/',i):depth-=1;i+=2
        elif depth:
            if text[i]=='\n':out.append('\n')
            i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    assert depth==0,'unclosed Lean comment'
    return ''.join(out)

def headers(text):
    return [re.sub(r'\s+',' ',m.group(0).split(':=',1)[0]).strip()
            for m in re.finditer(r'^theorem\s+[\s\S]*?:=',text,re.M)]

def main():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/generate_palomar.py'),'--check'],check=True)
    files=sorted((ROOT/'lean/DisplayedOrder').glob('*.lean'))+[ROOT/'lean/palomar/DisplayedOrder/Solution.lean']
    forbidden=re.compile(r'\b(?:sorry|admit|axiom|native_decide|sorryAx)\b|^\s*(?:unsafe|opaque|constant)\b',re.M)
    declarations=0
    for path in files:
        text=without_comments(path.read_text())
        assert not forbidden.search(text),f'proof escape in {path}'
        declarations+=len(re.findall(r'^theorem\s+',text,re.M))
        for module in re.findall(r'^import (DisplayedOrder\.[\w.]+)',text,re.M):
            assert (ROOT/'lean'/Path(*module.split('.'))).with_suffix('.lean').exists(),module
    palomar=ROOT/'lean/palomar/DisplayedOrder'
    challenge=without_comments((palomar/'Challenge.lean').read_text())
    solution=without_comments((palomar/'Solution.lean').read_text())
    assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
    assert headers(challenge)==headers(solution),'Challenge/Solution header mismatch'
    bare=challenge.split('namespace DisplayedOrderChallenge',1)[0]
    assert not re.search(r'^theorem\s+',bare,re.M),'proof theorem copied into independent definitions'
    for helper in ['difference_connected','edge_component','xor_same','xor_cancel_left','xor_cancel_right','affineEquiv','reflectionEquiv','normalize']:
        assert not re.search(r'\b'+helper+r'\b',bare),f'proof-dependent helper in Challenge: {helper}'
    targets=json.loads((palomar/'targets.json').read_text())
    comparator=json.loads((palomar/'comparator.json').read_text())
    expected=['DisplayedOrderChallenge.'+t['target'] for t in targets]
    assert comparator['theorem_names']==expected and len(set(expected))==len(expected)
    assert len(re.findall(r'\bsorry\b',challenge))==len(targets)
    assert comparator['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    import yaml,jsonschema
    metadata=yaml.safe_load((palomar/'formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata,schema)
    assert metadata['question_status']=='Claimed'
    assert metadata['formalization_status']=='Partial'
    assert [t['lean'] for t in metadata['alignment']['statements']]==expected
    assert metadata['status']['sorry_count']==0
    assert all(t['status'] == 'compiled-and-axiom-audited' for t in metadata['alignment']['statements'])
    report={'proof_files_audited':len(files),'proof_declarations_including_wrappers':declarations,
      'independent_matching_targets':len(targets),'intentional_challenge_holes':len(targets),
      'proof_dependent_helpers_copied':0,'metadata_schema':'official v0.4',
      'check_scope':'source alignment and metadata','graph_oracle_Lean_formalization':'not included; handwritten proof'}
    report.update(question_status=metadata['question_status'],formalization_status=metadata['formalization_status'])
    (ROOT/'checks/source-audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
