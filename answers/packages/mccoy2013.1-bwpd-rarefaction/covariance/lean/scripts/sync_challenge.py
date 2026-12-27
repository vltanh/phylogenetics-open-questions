#!/usr/bin/env python3
"""Generate or byte-check independent definitions and literal theorem signatures."""
from pathlib import Path
import re, sys, json
root = Path(__file__).resolve().parents[1]
targets = [
 ('Split','sum_split_fiber','U A hAU m k hk F'),
 ('Split','sum_split_samples','U A hAU m F'),
 ('Pair','sampleMean_pair_disjoint','U A B hA hB hAB m f g'),
 ('Pair','sampleMean_pair_nested','U A B hA hBA m f g'),
 ('Pair','sampleMean_pair','U A B hA hB hAB m f g'),
 ('Moments','expected_product','U m edges A hA hL length f g'),
 ('Moments','exact_covariance','U m edges A hA hL length f g'),
 ('Moments','exact_bwpd_variance','U m edges A hA hL length θ'),
 ('Moments','sampleVar_centered','U m hm F'),
 ('Moments','rarefaction_chebyshev','U m hm F t ht'),
]
defs = (root/'Rarefaction/Defs.lean').read_text()
defs += '\n' + (root/'RarefactionCovariance/Defs.lean').read_text().replace('import Rarefaction.Defs\n','')
header = '\nnamespace RarefactionCovarianceChallenge\nopen Finset Rarefaction RarefactionCovariance\n\n'
challenge = defs + header
solution = 'import RarefactionCovariance.Moments\n' + header
def theorem_statement(src, name):
    """Read either a tactic-style or term-style proof header; reject overscan."""
    declarations = re.findall(r'^theorem\s+' + re.escape(name) + r'\b', src, re.M)
    if len(declarations) != 1:
        raise RuntimeError('Expected exactly one declaration: ' + name)
    found = re.search(r'^theorem\s+' + re.escape(name) + r'\b.*?(?=\s*:=)', src, re.M | re.S)
    if found is None:
        raise RuntimeError('Missing theorem body: ' + name)
    statement = found[0].rstrip()
    if re.search(r'\n\s*(theorem|lemma|def|axiom)\s', statement):
        raise RuntimeError('Header swallowed another declaration: ' + name)
    return statement

assert theorem_statement('theorem test : True := True.intro\n', 'test') == 'theorem test : True'
for mod,name,args in targets:
    src=(root/f'RarefactionCovariance/{mod}.lean').read_text()
    statement=theorem_statement(src,name)
    challenge += statement+' := by\n  sorry\n\n'
    solution += statement+' := by\n  exact RarefactionCovariance.'+name+' '+args+'\n\n'
challenge+='end RarefactionCovarianceChallenge\n'
solution+='end RarefactionCovarianceChallenge\n'
expected_names = [name for _, name, _ in targets]
assert len(expected_names) == len(set(expected_names)) == 10
for source in (challenge, solution):
    names = re.findall(r'^theorem\s+(\w+)\b', source, re.M)
    assert names == expected_names, 'Duplicate, missing, or unexpected exported theorem'
outputs={
 'palomar/RarefactionCovariance/Challenge.lean':challenge,
 'palomar/RarefactionCovariance/Solution.lean':solution,
 'palomar/RarefactionCovariance/comparator.json':json.dumps({
  'challenge_module':'RarefactionCovariance.Challenge',
  'solution_module':'RarefactionCovariance.Solution',
  'theorem_names':['RarefactionCovarianceChallenge.'+x[1] for x in targets],
  'definition_names':[],
  'permitted_axioms':['propext','Quot.sound','Classical.choice'],
  'enable_nanoda':True,
 },indent=2)+'\n',
}
check='--check' in sys.argv
for name,content in outputs.items():
    p=root/name
    if check:
        if not p.exists() or p.read_text()!=content: raise SystemExit('Mismatch: '+name)
    else: p.write_text(content)
# Strip comments before scanning source proof/definition tokens. Deliberate Challenge
# placeholders are kept separate and are never imported by Solution.
for folder in ('Rarefaction','RarefactionCovariance'):
    for p in (root/folder).glob('*.lean'):
        txt=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
        txt=re.sub(r'--[^\n]*','',txt)
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',txt):
            raise SystemExit('Forbidden source token: '+str(p))
sol=outputs['palomar/RarefactionCovariance/Solution.lean']
if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',sol): raise SystemExit('Forbidden Solution token')
if 'import RarefactionCovariance.Challenge' in sol: raise SystemExit('Solution imports Challenge')
print(('Checked' if check else 'Generated')+' literal definitions and 10 unique Challenge/Solution signatures; no proof holes or custom axiom declarations in library/Solution source.')
print('This is a source check, not Lean elaboration, kernel checking, or a transitive axiom audit.')
