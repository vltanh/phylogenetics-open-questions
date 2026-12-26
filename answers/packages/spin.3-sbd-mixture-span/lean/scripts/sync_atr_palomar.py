#!/usr/bin/env python3
"""Generate/check a Mathlib-only ATR Challenge from exact canonical definitions.

No proof module is imported by the Challenge. Recursive tree types, finite
instances, model definitions, and theorem signatures are copied from source.
Structure-field proofs in definitions are only the canonical elementary API
obligations (e.g. linearity); no result theorem enters the Challenge.
"""
import argparse
import json
import re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'ATRSpan'
OUT=ROOT/'palomar/ATRSpan'
TARGETS=[
 ('Span','mem_nonsingularPhyloSpan_iff','π hπ hs hk p','Theorem 7, nonsingular ATR linear span'),
 ('Span','signedATRMixture_iff','π hπ hs hk p','Theorem 7, signed affine hull'),
 ('Span','linear_rule_complete','π hπ hs hk L','Theorem 7, complete linear invariants'),
 ('TreeUpper','treeLaw_linearConstraints','π hs t M hM','Theorem 7, actual-tree necessity'),
 ('ExplicitBasis','explicitBasis_mean','π hπ hs a j','Lemma 8, centered basis'),
 ('ExplicitBasis','explicitBasis_orthogonal','π hπ hs a i j','Lemma 8, orthonormality'),
 ('ExplicitBasis','explicitBasis_complete','π hπ hs a r s','Lemma 8, coordinate completeness'),
 ('ExplicitBasis','explicitBasis_third_ne_zero','π hπ hs hc a hmax i j k','Lemma 8, all cubic moments nonzero'),
 ('ExplicitBasis','exists_explicit_good_basis','π hπ hs hc','Lemma 8, unconditional good basis'),
 ('Modes','modeChoice_good','π f j₀ hπ hs hm ho t mode b','Lemma 9, positive commuting witnesses'),
 ('Modes','tree_mode_expansion','π f j₀ t mode','Lemma 9, exact tree finite differences'),
 ('Comb','comb_law','π f j n m hfirst','Lemma 9, exact comb contraction'),
 ('Witnesses','highInteraction_mem','π f hπ hs hm ho hq hc S hS mode','Lemma 9, all higher interactions'),
 ('Witnesses','pair_square_mem','π hπ hs i j hij u hu','Lemma 9, symmetric pair squares'),
 ('Nonsingular','nonsingularPhyloSpan_eq','π','Lemma 10, removal of all singular parameters'),
 ('Variable','mem_variableATRSpan_iff','hk p','Theorem 11, varying-composition ATR linear span'),
 ('Variable','signedVariableATRMixture_iff','hk p','Theorem 11, signed affine hull'),
 ('Variable','variable_linear_rule_complete','hk L','Theorem 11, complete linear invariants'),
]
VARS='variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]\n'

def source(module): return (BASE/(module+'.lean')).read_text()
def decl(module,name):
    m=re.search(r'^(?:def|abbrev) '+re.escape(name)+r'\b[\s\S]*?(?=\n\n)',source(module),re.M)
    if not m: raise ValueError((module,name))
    return m.group(0)+'\n'
def header(module,name):
    m=re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by',source(module),re.M)
    if not m: raise ValueError((module,name))
    return m.group(0)
def block(module,names,variables):
    return 'section '+module+'Definitions\n'+variables+'\n'+''.join(decl(module,n)+'\n' for n in names)+'end '+module+'Definitions\n\n'

def definitions():
    sbd=(ROOT/'SBDSpan/Defs.lean').read_text().split('namespace SBDSpan\n',1)[1].rsplit('end SBDSpan',1)[0].strip()
    across=re.search(r'^def AcrossMarginals\b[\s\S]*?(?=\n\n)',(ROOT/'SBDSpan/Variable.lean').read_text(),re.M).group(0)
    text='namespace SBDSpan\n'+sbd+'\n\n'+across+'\nend SBDSpan\n\nnamespace ATRSpan\n'
    simple='variable {κ J : Type*} [Fintype κ] [DecidableEq κ]\n'
    text+=block('Kernel',['Kernel','refresh','projection','spectralKernel','contrastBound','kernelRadius','MeanZero','Orthogonal','Reversible','Stochastic','Stationary'],simple)
    shape=source('Tree').split('inductive Shape where',1)[1].split('/-- Every nonroot vertex',1)[0]
    text+='inductive Shape where'+shape+'end Shape\n\n'
    text+=block('Tree',['TreeTensor','observationMask','treeLaw','GoodTreeKernels','treeSet','treeSpan','phyloSet','phyloSpan','choiceKernel','choiceCoeff'],
                'variable {κ J ι : Type*} [Fintype κ] [DecidableEq κ]\n')
    text+=block('ExplicitBasis',['weightedSum','pole','spike','rawVector','explicitBasis'],
                'variable {κ : Type*} [Fintype κ] [DecidableEq κ]\n')
    text+=block('Pruning',['leftKernels','rightKernels','leftRootKernel','rightRootKernel','leftPattern','rightPattern','message'],
                'variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ]\n')
    text+=block('Modes',['modeValue','modeKernel','modeChoice','modeCoeff','cubicMoment','modeTensor'],simple)
    text+=block('Comb',['comb','combFirst','combLastLeft','combLastRight','combModes','combCoefficient','squareMoment'],simple)
    text+=block('TensorAssembly',['Tensor','pairMarginal','PairSymmetric','LinearConstraints','coordinateEval','interactionML','basisInteraction','pairInteraction'],VARS)
    text+=block('Nonsingular',['regularize','nonsingularTreeSet','nonsingularTreeSpan','nonsingularPhyloSet','nonsingularPhyloSpan'],
                'variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]\n')
    pairvars='variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]\n'
    text+=block('Span',['SignedATRMixture'],pairvars)
    text+=block('Variable',['VariableConstraints','variableATRSet','variableATRSpan','SignedVariableATRMixture'],pairvars)
    return text+'end ATRSpan\n'

def generated():
    intro='noncomputable section\nopen scoped BigOperators\n'
    challenge='import Mathlib\n\n/-! Independent ATR Challenge: intentional holes only in target declarations. -/\n'+intro
    challenge+='\n-- BEGIN SHARED DEFINITIONS\n'+definitions()+'-- END SHARED DEFINITIONS\n\n'
    solution='import ATRSpan.Variable\n\n/-! Matching canonical proofs; source-reviewed and uncompiled. -/\n'+intro+'\n'
    section='namespace ATRSpanChallenge\nopen ATRSpan\n'+VARS+'\n'
    challenge+=section; solution+=section
    for module,name,args,label in TARGETS:
        h='/-- '+label+'. -/\n'+header(module,name)+'\n'
        challenge+=h+'  sorry\n\n'
        solution+=h+'  exact ATRSpan.'+name+' '+args+'\n\n'
    challenge+='end ATRSpanChallenge\n';solution+='end ATRSpanChallenge\n'
    comparator={'challenge_module':'ATRSpan.Challenge','solution_module':'ATRSpan.Solution',
      'theorem_names':['ATRSpanChallenge.'+t[1] for t in TARGETS], 'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    return {OUT/'Challenge.lean':challenge,OUT/'Solution.lean':solution,
            OUT/'comparator.json':json.dumps(comparator,indent=2)+'\n'}

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--check',action='store_true');args=parser.parse_args()
    for path,data in generated().items():
        if args.check: assert path.read_text()==data, str(path)+' is stale'
        else: path.parent.mkdir(parents=True,exist_ok=True);path.write_text(data)
    print(('Checked' if args.check else 'Generated')+f' independent ATR definitions and {len(TARGETS)} identical target signatures.')
if __name__=='__main__': main()
