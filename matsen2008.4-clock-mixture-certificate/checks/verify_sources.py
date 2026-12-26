#!/usr/bin/env python3
from pathlib import Path
import re,json,sys,yaml,jsonschema
BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/'lean/scripts'))
from sync_palomar import TARGETS,header

def run():
    defs=(BASE/'lean/ClockMixture/Defs.lean').read_text()
    challenge=(BASE/'lean/palomar/ClockMixture/Challenge.lean').read_text()
    solution=(BASE/'lean/palomar/ClockMixture/Solution.lean').read_text()
    assert challenge.startswith(defs+'\nnamespace ClockMixtureChallenge')
    for name,module,args,source in TARGETS:
        expected=header(name,module)
        for text in [challenge,solution]:
            actual=re.search(r'\btheorem '+re.escape(name)+r'\b[\s\S]*? := by',text).group(0)[:-len(' := by')]
            assert actual==expected,name
    files=list((BASE/'lean/ClockMixture').glob('*.lean'))+[BASE/'lean/palomar/ClockMixture/Solution.lean']
    for f in files:
        s=re.sub(r'/\-[\s\S]*?\-/','',f.read_text());s=re.sub(r'--[^\n]*','',s)
        assert not re.search(r'\b(sorry|admit)\b',s),f
        assert not re.search(r'^\s*(axiom|constant)\s',s,re.M),f
    assert len(re.findall(r'^\s*sorry\s*$',challenge,re.M))==len(TARGETS)
    meta=yaml.safe_load((BASE/'lean/palomar/ClockMixture/formalization.yaml').read_text())
    schema=json.loads((BASE/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(meta,schema)
    config=json.loads((BASE/'lean/palomar/ClockMixture/comparator.json').read_text())
    assert config['theorem_names']==['ClockMixtureChallenge.'+x[0] for x in TARGETS]
    manifest=json.loads((BASE/'lean/lake-manifest.json').read_text())
    mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(json.dumps({'matching_targets':len(TARGETS),'copied_definitions':'exact',
      'proof_placeholders':0,'new_axiom_declarations':0,'v0_4_schema':'valid',
      'mathlib_pin':mathlib['rev'],'lean_compilation':'not run'},indent=2))
if __name__=='__main__':run()
