#!/usr/bin/env python3
"""Generate/check independent Challenge definitions and exact Solution signatures."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Counting','rootAlloc_eq_cross','a'),
 ('Counting','cubic_nonnegative','x hx'),
 ('Smoothing','universal_quartic','x hx'),
 ('Smoothing','four_quartic','hn x hx'),
 ('Smoothing','universal_zero_support','x hx hs hz'),
 ('Smoothing','four_zero_support','hn x hx hs hz'),
 ('Counting','deficit_node','c n child'),
 ('Counting','finite_universal_bound','d T hT'),
 ('Counting','finite_four_bound','T hT'),
 ('Complete','complete_four_count','h'),
 ('Complete','complete_five_count','h'),
 ('Complete','complete_four_limit',''),
 ('Complete','complete_five_limit',''),
 ('Main','inducibility_four',''),
 ('Main','inducibility_ge_five','d hd'),
 ('Main','unbounded_inducibility',''),
]

def signature(module,name):
    text=(ROOT/'FourLeaf'/f'{module}.lean').read_text()
    start=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',text).start()
    end=re.search(r':=\s*by\b',text[start:]).start()+start
    return text[start:end].rstrip()

def generated():
    definitions=(ROOT/'FourLeaf'/'Defs.lean').read_text().split('import Mathlib\n',1)[1].strip()
    ch='import Mathlib\n\n/-! Independent mathematical challenge. Its intentional holes are excluded from the proof audit. -/\n\n-- BEGIN SHARED DEFINITIONS\n'+definitions+'\n-- END SHARED DEFINITIONS\n\nnamespace FourLeafChallenge\nopen FourLeaf\nopen Filter\nopen scoped BigOperators\n\n'
    sol='import FourLeaf.Main\n\n/-! Exact Challenge signatures, proved solely from the source library. -/\nnamespace FourLeafChallenge\nopen FourLeaf\nopen Filter\nopen scoped BigOperators\n\n'
    for module,name,args in TARGETS:
        sig=signature(module,name)
        ch+=sig+' := by\n  sorry\n\n'
        sol+=sig+' := by\n  exact FourLeaf.'+name+(' '+args if args else '')+'\n\n'
    ch+='end FourLeafChallenge\n'
    sol+='end FourLeafChallenge\n'
    audit='import Lean.Elab.Command\n'+''.join('import FourLeaf.'+name+'\n' for name in ['Defs','Smoothing','Counting','Complete','Main','Solution'])+'\n'
    for _,name,_ in TARGETS:
        audit+=f'#print axioms FourLeaf.{name}\n#print axioms FourLeafChallenge.{name}\n'
    audit+='\nopen Lean Elab Command\n\nelab "#auditFourLeaf" : command => do\n  let env ← getEnv\n  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n  let mut count : Nat := 0\n  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do\n    if (`FourLeaf).isPrefixOf moduleName && moduleName != `FourLeaf.Challenge then\n      for declaration in data.constNames do\n        count := count + 1\n        let dependencies ← liftCoreM <| collectAxioms declaration\n        unless dependencies.all (allowed.contains ·) do\n          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"\n  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."\n\n#auditFourLeaf\n'
    cfg={'challenge_module':'FourLeaf.Challenge','solution_module':'FourLeaf.Solution',
      'theorem_names':['FourLeafChallenge.'+name for _,name,_ in TARGETS],
      'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
    return {'palomar/FourLeaf/Challenge.lean':ch,'palomar/FourLeaf/Solution.lean':sol,
      'palomar/FourLeaf/comparator.json':json.dumps(cfg,indent=2)+'\n','scripts/Audit.lean':audit}

def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');args=p.parse_args()
    for name,content in generated().items():
        path=ROOT/name
        if args.check:
            assert path.read_text()==content, f'out of sync: {name}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    print(f'{len(TARGETS)} exact target signatures and independent shared definitions synchronized')
if __name__=='__main__':main()
