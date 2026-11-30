#!/usr/bin/env python3
"""Synchronize both Palomar metadata suites and future axiom-audit declarations."""
import importlib.util
import copy
from pathlib import Path
import yaml
ROOT=Path(__file__).resolve().parents[1]
def load(name):
    spec=importlib.util.spec_from_file_location(name,ROOT/'lean/scripts'/f'{name}.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
sbd=load('sync_palomar');atr=load('sync_atr_palomar')
old=yaml.safe_load((ROOT/'lean/palomar/SBDSpan/formalization.yaml').read_text())
title='Complete linear constraints for SBD and algebraic time-reversible mixtures'
for key,mod,namespace,desc in [
 ('SBDSpan',sbd,'SBDSpanChallenge','Complete positive and nonsingular SBD star spans for fixed and varying composition, including credited binary regimes.'),
 ('ATRSpan',atr,'ATRSpanChallenge','Complete positive nonsingular ATR tree spans for every positive composition on at least three states, and varying positive compositions. Only singleton and symmetric-pair constraints remain.')]:
    m=copy.deepcopy(old)
    m['project']['name']=title+' — '+key
    m['project']['description']=desc+' Partial for spin.3: covarion, convex membership and calibrated statistical integration are not claimed.'
    m['sources'][0].update(title=title,location=('docs/paper.pdf, Theorems 1, 5, 6 and Lemmas 2–4, 12' if key=='SBDSpan' else 'docs/paper.pdf, Theorems 7, 11 and Lemmas 8–10'),
        note='AI-assisted proposed all-state completeness results; known binary cases credited. Source-reviewed and uncompiled; no external publication or submission claim.')
    for src in m['sources']:
        if src.get('id')=='doi:10.1093/molbev/msr259':
            src['note']='Catalogue spin.3 asks for ATR, SBD and covarion extensions. The joint package settles SBD star and at-least-three-state ATR tree linear spans; covarion and calibrated selection remain open.'
        if src.get('id')=='arXiv:q-bio/0407035':
            src['note']='Original SBD/SD/ATR definitions, necessary singleton equalities and ATR pairwise symmetry are credited; the package addresses completeness of their mixture constraints.'
        if src.get('id')=='doi:10.1137/23M1605302':
            src['note']='ATR simultaneous diagonalization framework and restricted TN93 invariants. The new ATR proof explicitly constructs positive commuting kernels and actual tree contractions.'
    if not any(src.get('id')=='doi:10.1109/TCBB.2008.52' for src in m['sources']):
        m['sources'].append(dict(title='The identifiability of covarion models in phylogenetics',authors=['Elizabeth S. Allman','John A. Rhodes'],id='doi:10.1109/TCBB.2008.52',type='article',relationship='background',note='Stationary covarion model distinctions audited; no unformalized GTR/covarion bridge is claimed as a numbered result.',author_endorsement='not-contacted'))
    m['status']['scope']=f'This suite has {len(mod.TARGETS)} independent Challenge targets with canonical source-matching definitions and signatures. The joint manuscript has twelve numbered results and two suites totaling 43 targets. Partial for spin.3. No Lean elaboration, compilation, kernel replay, axiom extraction, Comparator or NanoDa run has occurred.'
    m['status']['main_results']=[dict(declaration=namespace+'.'+name,file=f'palomar/{key}/Solution.lean',sorry_count=0,comparator_config=f'palomar/{key}/comparator.json',literature_dependencies=[]) for _,name,_,_ in mod.TARGETS]
    m['automation']['methods'][0]['models']=['GPT-6 Astra Pro']
    m['automation']['methods'][0]['tool_setup']='Parallel repository/primary-literature audit; explicit constructive mathematics; pinned Mathlib API/source inspection; independent source review; exact rational star, basis, full vertex-state tree and nonsingular interpolation checks; LaTeX and rendered-page review. No Lean execution.'
    m['fidelity']['divergences']='All twelve numbered paper results have canonical draft Lean statements. Actual star and binary-tree likelihoods are defined as finite latent-state sums. Strict positivity and nonsingularity are proved for the stated span domain; signed affine hull is not convex membership. No general dimension formula, GTR/covarion bridge or statistical calibration theorem is claimed.'
    m['alignment']={'namespace':namespace,'statements':[dict(source=label,lean=namespace+'.'+name,module=key+'.Solution',status='source-reviewed-uncompiled',canonical=key+'.'+name) for _,name,_,label in mod.TARGETS]}
    path=ROOT/f'lean/palomar/{key}/formalization.yaml'
    path.write_text('# yaml-language-server: $schema=../formalization.schema.json\n'+yaml.safe_dump(m,sort_keys=False,allow_unicode=True,width=100))
audit='import SBDSpan.Solution\nimport ATRSpan.Solution\n\n/-! Future axiom report; not executed for this source-reviewed draft. -/\n'
for mod,ns in [(sbd,'SBDSpanChallenge'),(atr,'ATRSpanChallenge')]:
    audit+=''.join('#print axioms '+ns+'.'+name+'\n' for _,name,_,_ in mod.TARGETS)
(ROOT/'lean/scripts/Audit.lean').write_text(audit)
print('Updated two metadata suites and 43 future axiom-audit targets.')
