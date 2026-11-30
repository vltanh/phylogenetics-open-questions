#!/usr/bin/env python3
"""Regenerate literal interfaces, metadata, axiom-audit target list and archive.
No Lean or external registry is invoked. Run from any directory.
"""
from pathlib import Path
import argparse,hashlib,io,json,re,tarfile,gzip
import yaml

ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'Source':('Lemma 1',['extend_old_mean','extend_indicator_mean','extend_marginal','extend_old_covariance','extend_cross_covariance','extend_new_covariance']),
 'Factor':('Lemmas 2; Theorems 3-4',['root_factor','innovation_gram','extend_factor','score_factor']),
 'Mixture':('Lemma 5; Theorem 6; Corollary 7; Proposition 8',['mixture_mean','mixture_covariance','mixture_factor','gram_nonnegative','scaled_gram','innovation_aggregate']),
 'Replicates':('Proposition 11',['iid_average_mean','iid_average_covariance','global_class_average_covariance']),
 'JC':('Propositions 9-10',['jc_stochastic','jc_semigroup','jc_triple_total','jc_triplet_covariance','jc_scaled_covariance','jc_rate_mixture_means','jc_rate_mixture_obstruction'])}

EXACT_LABELS = {
 'extend_old_mean':'Lemma 1: preservation of old expectations',
 'extend_indicator_mean':'Lemma 1: conditional transition moment',
 'extend_marginal':'Lemma 1: new nucleotide marginal',
 'extend_old_covariance':'Lemma 1: old covariance preservation',
 'extend_cross_covariance':'Lemma 1: old/new covariance',
 'extend_new_covariance':'Lemma 1: new-state covariance',
 'root_factor':'Lemma 2: categorical root factor',
 'innovation_gram':'Lemma 2: innovation factor',
 'extend_factor':'Theorem 3: source-law extension preserves the factor',
 'score_factor':'Theorem 4: arbitrary reference scores',
 'mixture_mean':'Lemma 5: mixture mean',
 'mixture_covariance':'Lemma 5: mixture covariance',
 'mixture_factor':'Theorem 6: joint mixture factor',
 'gram_nonnegative':'Corollary 7: positive semidefiniteness',
 'scaled_gram':'Corollary 7: coordinate scaling',
 'innovation_aggregate':'Proposition 8: quadratic local application identity',
 'iid_average_mean':'Proposition 11: exact independent-average mean',
 'iid_average_covariance':'Proposition 11: exact independent-average covariance',
 'global_class_average_covariance':'Proposition 11: global-class averaging',
 'jc_stochastic':'Proposition 9: stochastic JC kernel',
 'jc_semigroup':'Proposition 9: JC path composition',
 'jc_triple_total':'Proposition 9: normalized finite joint source',
 'jc_triplet_covariance':'Proposition 9: exact JC mismatch covariance',
 'jc_scaled_covariance':'Proposition 9: classical Bulmer coefficient',
 'jc_rate_mixture_means':'Proposition 10: two-rate mismatch means',
 'jc_rate_mixture_obstruction':'Proposition 10: two-rate cross-covariance'}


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
            records.append({'name':name,'module':mod,'label':label,'variables':variables,'header':header,'args':explicit_args(header)})
    return records


def make_interfaces():
    recs=headers();defs=(ROOT/'lean/JointSupport/Defs.lean').read_text()
    challenge='''/- Independent statement of the finite-source factor construction.
Only Mathlib is imported; shared definitions are literal copies. Placeholders below
are intentional Challenge proof holes, not evidence of a completed verification. -/
-- BEGIN SHARED DEFINITIONS
'''+defs+'-- END SHARED DEFINITIONS\n\nnamespace JointSupportChallenge\nopen JointSupport\nopen scoped BigOperators\nnoncomputable section\n'
    solution='''module

public import JointSupport.Main

@[expose] public section

/-! Literal Challenge interfaces, proved by the source-reviewed uncompiled library.
This file does not import Challenge. -/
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
  logInfo m!"Checked {checked} declarations; only standard axioms."
end JointSupportAudit
#joint_support_audit
'''
    (ROOT/'lean/scripts/Audit.lean').write_text(audit)
    return recs


def make_metadata(recs):
    sources=[
      ('Distance-Based Phylogenetic Placement with Statistical Support',['Navid Bin Hasan','Metin Balaban','Avijit Biswas','Md. Shamsuzzoha Bayzid','Siavash Mirarab'],'10.3390/biology11081212','Source question; joint query-distance sampling proposed in section 4.'),
      ('Estimating the variability of substitution rates',['M. Bulmer'],'10.1093/genetics/123.3.615','Classical shared-query JC covariance, explicitly credited.'),
      ('Fast and accurate estimation of the covariance between pairwise maximum likelihood distances',['Manuel Gil'],'10.7717/peerj.583','Symmetric and general-model distance covariance prior work.'),
      ('Covariance decomposition for distance based species tree estimation',['Georgios Aliatimis','Ruriko Yoshida','Burak Boyacı','James A. Grant'],'10.1186/s12859-026-06495-z','Prior Gaussian covariance sampling for METAL support; not claimed new.')]
    data={
    'version':'v0.4',
    'project':{'name':'Linear-time joint covariance sampling for phylogenetic placement',
      'description':'Partial answer to hasan2022.1: an explicit finite-state tree Markov covariance factor for whole query-score vectors, arbitrary stochastic kernels and finite supplied mixtures. The local factor applies in O(r^2) operations per edge; exact finite-source extension, mixture and independent-replicate identities justify joint covariance sampling and distinguish site classes from a class held fixed across an alignment. The Gaussian interpretation and corrected distances are approximations. Classical covariance identities are credited. Source-reviewed Lean proof draft; uncompiled, no kernel or Comparator run, and no empirical support-calibration claim.',
      'authors':['The-Anh Vu-Le'],'license':'Apache-2.0','responsible_maintainers':['The-Anh Vu-Le']},
    'classification':{'arxiv':['q-bio.PE','math.ST'],'msc2020':['92D15','60J10','62H20']},
    'sources':[{'title':'Linear-time joint covariance sampling for phylogenetic placement','authors':['The-Anh Vu-Le'],'type':'paper','location':'docs/paper.tex','relationship':'formalizes','note':'This package manuscript. All numbered claims are mapped to literal Lean interfaces; Gaussian and runtime scope boundaries are explicit.'}]+[{'title':t,'authors':a,'id':'doi:'+doi,'type':'paper','location':'https://doi.org/'+doi,'relationship':'independently-proves' if doi=='10.1093/genetics/123.3.615' else 'background','note':note,'author_endorsement':'not-contacted'} for t,a,doi,note in sources]+[
      {'title':'Latent tree models','authors':['Piotr Zwiernik'],'id':'arxiv:1708.00847','type':'paper','location':'https://arxiv.org/abs/1708.00847','relationship':'background','note':'Section 2.3: established linear latent-tree moment viewpoint.','author_endorsement':'not-contacted'}],
    'related_formalizations':[],
    'status':{'scope':'All numbered finite-source algebraic claims have corresponding source-reviewed uncompiled proof drafts. The Gaussian/CLT facts, operation counts, padding/reindexing bookkeeping and Python implementation are outside kernel scope. No execution of Lean or Palomar checks is claimed.',
      'sorry_count':0,'sorry_in_definitions':0,
      'main_results':[{'declaration':'JointSupportChallenge.'+r['name'],'file':'palomar/JointSupport/Solution.lean','sorry_count':0,'comparator_config':'palomar/JointSupport/comparator.json','literature_dependencies':[]} for r in recs]},
    'automation':{'methods':[{'method':'agent','models':['GPT-6 Astra Pro'],'framework':'ChatGPT Work / OpenAI Codex','tool_setup':'Parallel research agents; primary-source web search, local Python rational checks, Lean source drafting without compilation, LaTeX/PDF rendering.','cost':{'wall_time':'not tracked','spend_usd':'not tracked','hardware':'provided execution environment'},'prompting_notes':'Choose unworked General placement questions; prioritize useful rigorous results; prepare paper, matching Lean draft and Palomar package.'}],
      'spend_usd':'not tracked','notes':'AI-assisted research and writing. No human line-by-line review. The expected/permitted standard axiom set is propext, Classical.choice and Quot.sound; no executed dependency audit is claimed.'},
    'fidelity':{'divergences':'The paper and theorem interfaces share the finite-state source model and algebraic proofs. Standard Gaussian/CLT interpretation, operation count and Python extraction are explicitly not formalized. Theorem 3 proves a source-law leaf extension from an already certified factor, rather than assuming the final covariance. Its finite-tree application is an unnumbered hand induction; no typed ordered-tree fold or padding/reindexing theorem is included. Source conditional laws are literal finite products.'},
    'review':{'status':'agent-reviewed','reviewers':['GPT-6 Astra Pro research agent','GPT-6 Astra Pro independent research agent','GPT-6 Astra Pro coordinating agent'],'notes':'Independent source review of Moments, Source, Factor and Mixture found no algebraic defect; coordinating-agent review covered Source, Replicates, JC and manuscript scope. Review corrected a universe parameter, module visibility, metadata and the boundary between the proved extension and hand-iterated tree application. No compilation, kernel checking, runtime axiom audit, Comparator, NanoDa, human peer review or external registry action.'},
    'alignment':{'namespace':'JointSupportChallenge','statements':[{'source':EXACT_LABELS[r['name']],'lean':'JointSupportChallenge.'+r['name'],'module':'JointSupport.Solution','status':'source-reviewed-uncompiled','note':'Literal Challenge/Solution header; full library proof draft.'} for r in recs]},
    'acknowledgements':'Lean 4 and Mathlib; the credited original authors of covariance and latent-tree theory.'}
    (ROOT/'lean/palomar/JointSupport/formalization.yaml').write_text(yaml.safe_dump(data,sort_keys=False,allow_unicode=True))


def archive():
    import subprocess, sys
    subprocess.run([sys.executable, str(ROOT/'checks/build_submission.py')], check=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--archive',action='store_true');p.add_argument('--interfaces',action='store_true');args=p.parse_args()
    if args.interfaces:
        r=make_interfaces();make_metadata(r);print('interfaces',len(r))
    if args.archive:archive()
