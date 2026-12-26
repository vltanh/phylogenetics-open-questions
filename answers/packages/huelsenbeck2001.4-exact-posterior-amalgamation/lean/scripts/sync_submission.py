#!/usr/bin/env python3
"""Generate/check exact standalone definitions and theorem signature interfaces.
This is a source-level consistency check, not Lean elaboration or kernel verification.
"""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
PKG=ROOT/'palomar'/'PosteriorAmalgamation'
TARGETS=[
 ('retained_taxon_count','Trees','prune_count','Tree.prune_count','Lemma 1: retained-label multiplicity'),
 ('child_swap_counts','Trees','Same.count_eq','Tree.Same.count_eq','Lemma 1: child swaps preserve counts'),
 ('coordinate_decomposition','Trees','decompose_same','decompose_same','Lemma 1: decomposition up to child orientation'),
 ('induced_core','Trees','decompose_core','decompose_core','Lemma 1: decomposition computes restriction'),
 ('sunflower_gluing','Trees','sunflower_gluing','Decor.sunflower_gluing','Theorem 2: literal pruning of a simultaneous lift'),
 ('sampler_normalization','Coupling','coupling_total','coupling_total','Theorem 2: latent-core law normalization'),
 ('actual_tree_marginals','Coupling','sampler_tree_marginal','sampler_tree_marginal','Theorem 2: distribution of actual tree restrictions'),
 ('ordinary_kl','Information','entropy_eq_KL','entropy_eq_KL','Theorem 3: actual KL objective'),
 ('core_probability','Information','barycenter_probability','barycenter_probability','Corollary 4: normalized common-core barycenter'),
 ('exact_gap','Information','loss_decomposition','loss_decomposition','Theorem 3: full gap identity'),
 ('sharp_lower_bound','Information','loss_lower_bound','loss_lower_bound','Corollary 4: sharp lower bound'),
 ('attainment','Information','loss_attained','loss_attained','Corollary 4: attaining conditional law'),
 ('all_optimal_marginals','Information','loss_eq_iff','loss_eq_iff','Corollary 4: all minimizers'),
 ('exact_compatibility','Information','js_zero_iff','js_zero_iff','Corollary 4: zero-discrepancy criterion')]

def generated():
    defs=(ROOT/'PosteriorAmalgamation'/'Defs.lean').read_text()
    defs=defs.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
    head='import Mathlib\n\nnoncomputable section\n\nnamespace PosteriorAmalgamation\n\n'+defs+'\nend PosteriorAmalgamation\n\n'
    opens='open scoped BigOperators Classical\nopen PosteriorAmalgamation PosteriorAmalgamation.Tree PosteriorAmalgamation.Decor\nnamespace PosteriorAmalgamationChallenge\n\n'
    challenge=head+opens
    solution='import PosteriorAmalgamation.Main\n\nnoncomputable section\n\n'+opens
    for name,module,decl,qualified,source in TARGETS:
        text=(ROOT/'PosteriorAmalgamation'/f'{module}.lean').read_text()
        match=re.search(r'(?m)^theorem '+re.escape(decl)+r'\b',text)
        if not match:raise ValueError(decl)
        end=text.index(' := by',match.start())
        signature=text[match.start():end].replace('theorem '+decl,'theorem '+name,1)
        signature=re.sub(r'(?<![\w.])Tree\b', 'PosteriorAmalgamation.Tree', signature)
        challenge+=f'/-- {source}. -/\n'+signature+' := by\n  sorry\n\n'
        solution+=f'/-- {source}. -/\n'+signature+' := by\n  apply PosteriorAmalgamation.'+qualified+' <;> assumption\n\n'
    challenge+='end PosteriorAmalgamationChallenge\n';solution+='end PosteriorAmalgamationChallenge\n'
    config={'challenge_module':'PosteriorAmalgamation.Challenge','solution_module':'PosteriorAmalgamation.Solution',
            'theorem_names':['PosteriorAmalgamationChallenge.'+t[0] for t in TARGETS],
            'definition_names':[],'permitted_axioms':['propext','Classical.choice','Quot.sound'],'enable_nanoda':True}
    audit = """import Lean.Elab.Command
import PosteriorAmalgamation.Main
import PosteriorAmalgamation.Solution

"""
    audit += ''.join('#print axioms PosteriorAmalgamation.' + target[3] + '\n' for target in TARGETS)
    audit += """
open Lean Elab Command

elab "#auditPosteriorAmalgamation" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`PosteriorAmalgamation).isPrefixOf moduleName && moduleName != `PosteriorAmalgamation.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditPosteriorAmalgamation
"""
    return {PKG/'Challenge.lean':challenge,PKG/'Solution.lean':solution,PKG/'comparator.json':json.dumps(config,indent=2)+'\n',ROOT/'scripts'/'Audit.lean':audit}

args=argparse.ArgumentParser();args.add_argument('--check',action='store_true');check=args.parse_args().check
for path,content in generated().items():
    if check:
        if not path.exists() or path.read_text()!=content:raise SystemExit('MISMATCH '+str(path))
    else:path.write_text(content)
for path in list((ROOT/'PosteriorAmalgamation').glob('*.lean'))+[PKG/'Solution.lean']:
    # Strip ordinary comments for this supplementary lexical admission audit.
    text=re.sub(r'/\-.*?\-/','',path.read_text(),flags=re.S)
    text=re.sub(r'--[^\n]*','',text)
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',text):raise SystemExit('PROOF HOLE '+str(path))
print(f'{len(TARGETS)} exact standalone signatures; definitions synchronized; no admissions in proof library/Solution')
