#!/usr/bin/env python3
"""Synchronize independent Palomar definitions/target statements.

No Lean process is invoked. Run --check for byte-exact verification.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
 ('Quartets','pairCut_iff_two_triples','NearAnchor.pairCut_iff_two_triples','H lam a b c d','Lemma 1, paired-cluster equivalence'),
 ('Quartets','quartet_iff_two_branches','NearAnchor.quartet_iff_two_branches','t ht q','Lemma 1, exceptional quartet'),
 ('Quartets','anchor_reduction','NearAnchor.anchor_reduction','t anchor a b c fresh ha hc','Lemma 1, anchor conversion'),
 ('Quartets','feasible_iff_branch','NearAnchor.feasible_iff_branch','X R E','Theorem 2, feasibility equivalence'),
 ('Quartets','branch_oracle_correct','NearAnchor.branch_oracle_correct','oracle X correct R E hr hq','Theorem 2, proper-triple oracle composition'),
 ('Quartets','branch_count','NearAnchor.branch_count','k','Theorem 2, branch count'),
 ('Quartets','branch_size','NearAnchor.branch_size','R E choice','Theorem 2, branch size'),
 ('Insertion','insertion_count','NearAnchor.Tree.insertion_count','t x','Lemma 3, number of insertion sites'),
 ('Insertion','prune_inserted','NearAnchor.Tree.prune_inserted','t x hx hu','Lemma 3, literal deletion inverse'),
 ('Insertion','insertions_nodup','NearAnchor.Tree.insertions_nodup','t x hx','Lemma 3, distinct insertions'),
 ('Insertion','insertion_parent_unique','NearAnchor.Tree.insertion_parent_unique','s t x hs ht hu hv','Lemma 3, disjoint parent families'),
 ('Insertion','inserted_canonical','NearAnchor.Tree.inserted_canonical','t ht x hx hu','Lemma 3, canonical representation'),
 ('Enumeration','extensions_nodup','NearAnchor.extensions_nodup','xs nodup t fresh','Theorem 4, unique insertion histories'),
 ('Main','prefix_oracle_correct','NearAnchor.prefix_oracle_correct','oracle X buildCorrect prefixProperty R E hr hq xs t h','Theorem 4, actual completion query'),
 ('Main','enumerate_exact','NearAnchor.enumerate_exact','oracle X buildCorrect prefixProperty R E hr hq xs t h','Theorem 4, exact filtered enumeration'),
 ('Main','all_solutions','NearAnchor.all_solutions','oracle X buildCorrect prefixProperty R E hr hq xs a h','Theorem 4, every actual tree exactly once'),
 ('Enumeration','two_output_classification','NearAnchor.two_output_classification','L','Corollary 5, uniqueness'),
 ('Enumeration','another_solution_prefix','NearAnchor.another_solution_prefix','L hn B','Corollary 5, supplied solutions'),
 ('Enumeration','delay_arithmetic','NearAnchor.delay_arithmetic','n k B overhead nodeCalls hcalls hlocal','Section 4, scalar delay accounting only'),
]


def signature(module,name):
    text=(ROOT/'NearAnchor'/f'{module}.lean').read_text()
    match=re.search(r'^theorem '+re.escape(name)+r'\b',text,re.M)
    if match is None:
        raise ValueError(name)
    end=text.index(' := by',match.start())
    return text[match.start():end]


def desired():
    defs=(ROOT/'NearAnchor/Defs.lean').read_text()
    shared=defs[defs.index('-- BEGIN SHARED DEFINITIONS'):defs.index('-- END SHARED DEFINITIONS')+len('-- END SHARED DEFINITIONS')]
    challenge='module\n\npublic import Mathlib.Tactic\npublic import Mathlib.Data.Finset.Powerset\n\n@[expose] public section\n\n'+shared+'\n\nnamespace NearAnchorChallenge\nopen NearAnchor\nattribute [local instance] Classical.propDecidable\n\n'
    solution='module\n\npublic import NearAnchor.Main\n\n@[expose] public section\n\nnamespace NearAnchorChallenge\nopen NearAnchor\nattribute [local instance] Classical.propDecidable\n\n'
    for mod,name,qual,args,source in TARGETS:
        sig=signature(mod,name)
        challenge+=f'/-- {source}. Intentional challenge target. -/\n'+sig+' := by\n  sorry\n\n'
        solution+=f'/-- {source}. -/\n'+sig+f' := by\n  exact {qual} {args}\n\n'
    challenge+='end NearAnchorChallenge\n'
    solution+='end NearAnchorChallenge\n'
    config={
      'challenge_module':'NearAnchor.Challenge','solution_module':'NearAnchor.Solution',
      'theorem_names':['NearAnchorChallenge.'+v[1] for v in TARGETS],
      'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True,
    }
    audit='module\n\nimport NearAnchor.Main\n\n'+''.join('#print axioms '+v[2]+'\n' for v in TARGETS)
    return {'palomar/NearAnchor/Challenge.lean':challenge,
      'palomar/NearAnchor/Solution.lean':solution,
      'palomar/NearAnchor/comparator.json':json.dumps(config,indent=2)+'\n',
      'scripts/Audit.lean':audit}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    for path,text in desired().items():
        target=ROOT/path
        if a.check:
            assert target.read_text()==text, f'out of sync: {path}'
        else:
            target.write_text(text)
    for path in list((ROOT/'NearAnchor').glob('*.lean'))+[ROOT/'palomar/NearAnchor/Solution.lean']:
        text=path.read_text()
        assert text.startswith('module\n'),f'module header: {path}'
        assert not re.search(r'\b(sorry|admit|axiom)\b', re.sub(r'/\-.*?\-/','',text,flags=re.S)),f'proof placeholder: {path}'
    challenge=ROOT/'palomar/NearAnchor/Challenge.lean'
    assert len(challenge.read_text().splitlines())<=1000
    assert challenge.stat().st_size<=100*1024
    print(json.dumps({'targets':len(TARGETS),'definitions':'exact byte match','statements':'exact byte match','lean_compiled':False}))

if __name__=='__main__':main()
