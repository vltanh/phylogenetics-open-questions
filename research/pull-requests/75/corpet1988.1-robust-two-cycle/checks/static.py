"""Check copied definitions, exact target statements, imports, and admissions.

This is a source check, not a Lean build or kernel check.
"""
from pathlib import Path
import json,re,subprocess,sys
ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'
subprocess.run([sys.executable,str(LEAN/'scripts/sync_challenge_defs.py'),'--check'],check=True)
challenge=(LEAN/'palomar/CorpetCycle/Challenge.lean').read_text()
solution=(LEAN/'palomar/CorpetCycle/Solution.lean').read_text()
def signature(text,name):
    m=re.search(r'\btheorem '+re.escape(name)+r'\b([\s\S]*?)\s*:= by',text)
    assert m,name
    return ' '.join(m.group(1).split())
targets=json.loads((ROOT/'checks/targets.json').read_text())
for t in targets:
    name=t['declaration'].split('.')[-1]
    source=(LEAN/f"CorpetCycle/{t['source_module']}.lean").read_text()
    assert signature(source,name)==signature(challenge,name)==signature(solution,name),name
assert re.findall(r'^public import (.+)$',challenge,re.M)==['Mathlib']
for f in list((LEAN/'CorpetCycle').glob('*.lean'))+[LEAN/'palomar/CorpetCycle/Solution.lean']:
    text=f.read_text()
    assert text.startswith('module\n'),f
    # Non-nested block comments are sufficient for the source conventions here.
    text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
    text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text),f
config=json.loads((LEAN/'palomar/CorpetCycle/comparator.json').read_text())
assert config['theorem_names']==[t['challenge'] for t in targets]
manifest=json.loads((LEAN/'lake-manifest.json').read_text())
assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert next(x for x in manifest['packages'] if x['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(f'{len(targets)} synchronized target statements; proof-source and dependency-pin checks passed.')
print('Lean elaboration/kernel checks, axiom audit, Comparator and NanoDa were NOT run.')
