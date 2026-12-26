#!/usr/bin/env python3
"""Regenerate or check independent Challenge definitions and identical theorem headers."""
from pathlib import Path
import argparse, json, re
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'OneHotPruning'; OUT=ROOT/'palomar'/'OneHotPruning'
TARGETS=[
 ('OneHot','pair_identity','u v δ a b'),
 ('OneHot','cross_cost_identity','u v δ a b'),
 ('OneHot','nodeBase_same_cell',"u v δ a a' b b' ha hb"),
 ('Core','suite_identity','S K δ v rd re rf rg hδ hv hd he hf hg'),
 ('Core','losses_union','hs'),
 ('Core','dominance_only_self','hδ hv hdom'),
 ('Blocks','trace_timesA','x'),
 ('Blocks','trace_timesB','x'),
 ('Blocks','reachable_three_power','k'),
 ('Execution','prunedRun_eq_unprunedRun','generate base δ v hδ hv'),
 ('Execution','source_cell_score','u v δ a a₀ b b₀ ha hb'),
 ('Execution','timeSignature_advance','a b newA newB clock ha hb'),
 ('Execution','timestamp_transition_congruent',"a a' b b' newA newB clock clock' ha hb ha' hb' heq"),
 ('LastMove','timestamp_last_direction','a b m n d clock ha hb'),
 ('LastMove','generated_allowed_successors','s r m n d e next heq'),
 ('Main','terminal_exponential_general','k hk K δ v hδ hv'),
 ('Main','terminal_exponential','k hk'),
]
VARS='''variable {α : Type*} [DecidableEq α]
variable {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N]
'''
def get(file): return (LIB/(file+'.lean')).read_text()
def span(file,start,end):
    s=get(file); return s[s.index(start):s.index(end)].rstrip()+'\n'
def declaration(file,name):
    s=get(file); m=re.search(r'^(?:noncomputable )?(?:def|abbrev|instance|theorem) '+re.escape(name)+r'\b',s,re.M)
    if not m: raise ValueError((file,name))
    end=re.search(r'\n(?:(?:/--|/-!)[\s\S]*?\n)?(?:noncomputable )?(?:def|abbrev|instance|theorem|end|variable)\b',s[m.start()+1:])
    return s[m.start():m.start()+1+end.start()].rstrip()+'\n' if end else s[m.start():].rstrip()+'\n'
def model():
    defs=get('Defs').removeprefix('import Mathlib\n').rstrip()
    defs=defs[:defs.rindex('end OneHotPruning')]
    out='import Mathlib\n\n/-! Independent challenge model, copied from canonical definitions. -/\n'+defs
    out+='\n'+VARS+'\n'
    for file,name in [
      ('Execution','CoveredSignature'),('Execution','minimumCandidate'),('Execution','pruneCovered'),
      ('Execution','prunedRun'),('Execution','unprunedRun'),('OneHot','signature_covers'),
      ('Execution','coveredTimeSignature'),('Execution','advanceSignature'),('Execution','advanceTimes'),
      ('LastMove','decodedMove'),('LastMove','newRowA'),('LastMove','newRowB'),
      ('Main','signatureFinite'),('Main','terminalCandidates'),('Main','coveredBlockFamily')]:
        out+='\n'+declaration(file,name)
    out+='\nend OneHotPruning\n'
    return out

def interfaces():
    suffix='\nnamespace OneHotPruningChallenge\nopen OneHotPruning\n'+VARS+'\n'
    challenge=model()+suffix
    solution='import OneHotPruning.Main\n\n/-! Same theorem statements as Challenge; no import of admitted challenges. -/\n'+suffix
    for file,name,args in TARGETS:
        s=get(file); start=s.index('theorem '+name); stop=s.index(' := by',start)
        header=s[start:stop]
        challenge+=header+' := by\n  sorry\n\n'
        solution+=header+' := by\n  exact OneHotPruning.'+name+(' '+args if args else '')+'\n\n'
    challenge+='end OneHotPruningChallenge\n';solution+='end OneHotPruningChallenge\n'
    config={'challenge_module':'OneHotPruning.Challenge','solution_module':'OneHotPruning.Solution',
      'theorem_names':['OneHotPruningChallenge.'+n for _,n,_ in TARGETS],
      'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    return {'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(config,indent=2)+'\n'}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');a=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    for name,content in interfaces().items():
        p=OUT/name
        if a.check:
            assert p.read_text()==content, f'{name} differs from canonical definitions or headers'
        else: p.write_text(content)
    print(f'{len(TARGETS)} theorem interfaces and independent definitions '+('match' if a.check else 'written'))
