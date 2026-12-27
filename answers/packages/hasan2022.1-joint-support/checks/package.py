#!/usr/bin/env python3
"""Regenerate Challenge, Solution and the matching target and audit lists.
"""
from pathlib import Path
import json,re

ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'Main':('Theorems 12 and 13',['edge_reorder', 'edge_histogram', 'compressed_step', 'support_accuracy']),
 'Source':('Lemma 1',['extend_old_mean','extend_indicator_mean','extend_marginal','extend_old_covariance','extend_cross_covariance','extend_new_covariance']),
 'Factor':('Lemma 2 and Theorems 3 and 4',['root_factor','innovation_gram','extend_factor','score_factor']),
 'Mixture':('Lemma 5, Theorem 6, Corollary 7 and Proposition 8',['mixture_mean','mixture_covariance','mixture_factor','gram_nonnegative','scaled_gram','innovation_aggregate']),
 'Replicates':('Proposition 11',['iid_average_mean','iid_average_covariance','global_class_average_covariance']),
 'JC':('Propositions 9-10',['jc_stochastic','jc_semigroup','jc_triple_total','jc_triplet_covariance','jc_scaled_covariance','jc_rate_mixture_means','jc_rate_mixture_obstruction'])}

def explicit_args(header):
    # Collect only top-level explicit binders before the result-type colon.
    args=[]; stack=[]; start=None; stop=False
    for i,ch in enumerate(header):
        if ch in '([{':
            if not stack and ch=='(':start=i+1
            stack.append(ch)
        elif ch in ')]}':
            if len(stack)==1 and stack[0]=='(':
                before=header[start:i].split(':',1)[0].strip()
                if before and all(re.fullmatch(r"[\wΩΩ'₀₁₂]+",x) for x in before.split()): args.extend(before.split())
            if stack:stack.pop()
        elif ch==':' and not stack:break
    return args


def headers():
    records=[]
    for mod,(label,names) in TARGETS.items():
        text=(ROOT/'lean/JointSupport'/f'{mod}.lean').read_text()
        variables=re.search(r'^variable .*$',text,re.M).group(0) if re.search(r'^variable .*$',text,re.M) else ''
        for name in names:
            m=re.search(r'^theorem '+name+r'\b[\s\S]*? := by',text,re.M)
            if not m:raise RuntimeError(name)
            header=m.group(0)[:-6]  # remove ' := by'
            records.append({'name':name,'module':mod,'label':label,'variables':variables.replace(' [DecidableEq S]', '') if name in ('extend_old_mean','extend_old_covariance') else variables,'header':header,'args':explicit_args(header)})
    return records


def make_interfaces():
    recs=headers();defs=(ROOT/'lean/JointSupport/Defs.lean').read_text()
    challenge='''-- BEGIN SHARED DEFINITIONS
'''+defs+'-- END SHARED DEFINITIONS\n\nnamespace JointSupportChallenge\nopen JointSupport\nopen scoped BigOperators\nnoncomputable section\n'
    solution='''module

public import JointSupport.Main

@[expose] public section

/-! The library supplies the proofs of the Challenge statements.
-/
namespace JointSupportChallenge
open JointSupport
open scoped BigOperators
noncomputable section
'''
    for r in recs:
        opening='\nsection\n'+r['variables']+'\n'
        challenge+=opening+r['header']+' := by\n  sorry\nend\n'
        solution+=opening+r['header']+' := by\n'+('  exact JointSupport.'+r['name']+' '+ ' '.join(r['args'])).rstrip()+'\nend\n'
    challenge+='\nend\nend JointSupportChallenge\n';solution+='\nend\nend JointSupportChallenge\n'
    p=ROOT/'lean/palomar/JointSupport';p.mkdir(parents=True,exist_ok=True)
    (p/'Challenge.lean').write_text(challenge);(p/'Solution.lean').write_text(solution)
    defs_names=re.findall(r'^def (\w+)',defs,re.M)
    config={'challenge_module':'JointSupport.Challenge','solution_module':'JointSupport.Solution',
     'theorem_names':['JointSupportChallenge.'+r['name'] for r in recs],
     'definition_names':[],
     'permitted_axioms':['propext','Classical.choice','Quot.sound'],'enable_nanoda':True}
    (p/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
    (ROOT/'checks/targets.json').write_text(json.dumps(recs,indent=2)+'\n')
    imports='\n'.join('import all JointSupport.'+m for m in ['Defs','Moments','Source','Factor','Mixture','Replicates','JC','Main','Solution'])
    targets='\n'.join('  #print axioms JointSupportChallenge.'+r['name'] for r in recs)
    audit='''module
public meta import Lean.Elab.Command
'''+imports+'''
open Lean Elab Command
namespace JointSupportAudit
meta def targets : List Name :=
  ['''+',\n   '.join('``JointSupportChallenge.'+r['name'] for r in recs)+''']
meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`JointSupport).isPrefixOf m && m != `JointSupport.Challenge then
      for c in d.constNames do
        names := names.insert c
  return names
elab "#joint_support_audit" : command => do
  let env ← getEnv
  let names := libraryConstants env
  let mut checked : Nat := 0
  for name in names do
    let axioms ← liftCoreM <| collectAxioms name
    if axioms.any (!permitted.contains ·) then
      throwError "Nonstandard axiom dependency in {name}: {axioms}"
    checked := checked + 1
  for name in targets do
    unless (env.find? name).isSome do throwError "Missing target {name}"
    let axioms ← liftCoreM <| collectAxioms name
    logInfo m!"{name}: {axioms}"
  logInfo m!"Checked {checked} declarations for standard axiom dependencies."
end JointSupportAudit
#joint_support_audit
'''
    (ROOT/'lean/scripts/Audit.lean').write_text(audit)
    return recs


if __name__ == '__main__':
    make_interfaces()
