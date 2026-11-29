#!/usr/bin/env python3
"""Generate/check independent statements and namespace-adjusted proof replay."""
import pathlib,re,json,sys
root=pathlib.Path(__file__).resolve().parents[1]
defs=(root/'PaparaErasure/Defs.lean').read_text()
proof=(root/'PaparaErasure/Main.lean').read_text()
defbody=defs.split('namespace PaparaErasure\n',1)[1].rsplit('\nend PaparaErasure',1)[0]
proofbody=proof.split('namespace PaparaErasure\n',1)[1].rsplit('\nend PaparaErasure',1)[0]
parts=re.findall(r'(?ms)^ theorem (\w+)(.*?)(?=^ theorem |\Z)',proofbody)
headers=[]
for name,body in parts:
    header=body.split(' := by',1)[0]
    headers.append((name,header))
intro='import Mathlib\n\nnamespace PaparaErasureChallenge\n'
end='\nend PaparaErasureChallenge\n'
challenge=intro+defbody+'\n'+''.join('\ntheorem '+n+h+' := by\n  sorry\n' for n,h in headers)+end
solution=intro+defbody+'\n'+proofbody+end
folder=root/'palomar/PaparaErasure'
outputs={folder/'Challenge.lean':challenge,folder/'Solution.lean':solution,
root/'scripts/Audit.lean':'import PaparaErasure.Main\n\n'+''.join('#print axioms PaparaErasure.'+n+'\n' for n,h in headers)}
for p,s in outputs.items():
    if '--check' in sys.argv: assert p.read_text()==s, f'stale {p}'
    else: p.write_text(s)
config={'challenge_module':'PaparaErasure.Challenge','solution_module':'PaparaErasure.Solution',
        'theorem_names':['PaparaErasureChallenge.'+n for n,h in headers],
        'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
p=folder/'comparator.json'
if '--check' in sys.argv: assert json.loads(p.read_text())==config
else: p.write_text(json.dumps(config,indent=2)+'\n')
for p in list((root/'PaparaErasure').glob('*.lean'))+[folder/'Solution.lean']:
    s=re.sub(r'(?s)/\-.*?\-/','',p.read_text()); s=re.sub(r'--[^\n]*','',s)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s),p
assert len(challenge.encode())<100*1024 and len(challenge.splitlines())<=1000
assert 'import Mathlib\n'==challenge[:len('import Mathlib\n')]
print(f'{len(headers)} target headers, copied definitions and full proof replay synchronized; source guards passed')
