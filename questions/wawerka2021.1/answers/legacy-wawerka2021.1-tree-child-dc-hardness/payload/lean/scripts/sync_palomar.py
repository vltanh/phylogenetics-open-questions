#!/usr/bin/env python3
"""Rebuild independent Palomar modules from exact definitions and theorem headers."""
from pathlib import Path
import json, re
ROOT=Path(__file__).resolve().parents[2]
LIB=ROOT/'lean/TreeChildDCHardness'
DEST=ROOT/'lean/palomar/TreeChildDCHardness'
TARGETS = [
('network_binary_tree_child','(n := n) (L := L)','Lemma 2: binary degrees and tree-child condition'),
('root_reaches','s v','Lemma 2: every network vertex is reachable from the root'),
('network_acyclic','v','Lemma 2: acyclicity'),
('temporal_on_arc','h','Lemma 2: temporal certificate on every actual arc'),
('normal_parent_condition','hr hu hv hne','Lemma 2: reticulation parents are incomparable'),
('arc_not_shortcut','huv huw hwv','Lemma 2: absence of shortcut arcs'),
('all_leaves_contemporaneous','x','Lemma 2: all species leaves have the same time'),
('reticulation_count','(n := n) (L := L)','Lemma 2: exactly two reticulations per nonterminal'),
('local_display','(L := L) s','Section 3: concrete unary-suppression equations'),
('local_display_unique','s F G hF hG','Section 3: the concrete contracted switching tree is unique'),
('leafPath_realized','s x','Table 1: each explicit path is realized in the actual tree'),
('displayed_tree_unique_labels','(L := L) s','Section 3: the species tree has every taxon exactly once'),
('leaf_depth_identity','s x','Table 1: exact baseline plus increment formula'),
('exact_cost_identity','(L := L) s es','Lemma 3: exact DC identity for the actual gene tree'),
('delta_bound','(L := L) s es','Lemma 3: bounded leaf-depth error'),
('lca_sum_bounds','(L := L) s es','Lemma 3: same-color versus different-color LCA bounds'),
('threshold_gap','s es k hk','Lemma 4: threshold implication and no-case gap of three'),
('switching_threshold_iff','s es k hk','Lemma 4: switching-by-switching decision equivalence'),
('reduction_iff','es k hk','Theorem 1: concrete finite many-one equivalence'),
('every_species_in_gene','es x','Theorem 1: every species occurs in the constructed gene tree'),
('polynomial_output_counts','es','Theorem 1: explicit polynomial output sizes'),
('nonnegative_threshold','es k','Theorem 1: nonnegative decision threshold'),
('taxa_card','(n := n) (L := L)','Lemma 2: exact taxon count'),
('vertices_card','(n := n) (L := L)','Lemma 2: exact network vertex count'),
('gene_edges_count','(L := L) es','Equation 3 and Theorem 1: exact gene edge count'),
('coloring_lift_surjective','c','Lemma 2: every terminal-fixing coloring has a switching'),
]

def header(name):
    for f in sorted(LIB.glob('*.lean')):
        src=f.read_text()
        m=re.search(r'^theorem '+re.escape(name)+r'\b',src,re.M)
        if not m:continue
        depth=0;i=m.start()
        while i<len(src):
            if src[i] in '([{':depth+=1
            elif src[i] in ')]}':depth-=1
            if depth==0 and src[i:i+2]==':=':return src[m.start():i].rstrip()
            i+=1
    raise ValueError('Missing declaration '+name)

def expected_modules():
    definitions=(LIB/'Defs.lean').read_text()
    opening='\nnamespace TreeChildDCHardnessChallenge\n\nopen TreeChildDCHardness\nopen scoped BigOperators\n\n'
    assert not re.search(r'^(?:theorem|lemma|axiom|constant)\b',definitions,re.M)
    challenge='import TreeChildDCHardness.Defs\n'+opening
    solution='import TreeChildDCHardness.Main\n'+opening
    for name,args,_ in TARGETS:
        h=header(name)
        challenge+=h+' := by\n  sorry\n\n'
        solution+=h+' := by\n  exact TreeChildDCHardness.'+name+' '+args+'\n\n'
    ending='end TreeChildDCHardnessChallenge\n'
    return challenge+ending,solution+ending

def main():
    DEST.mkdir(parents=True,exist_ok=True)
    challenge,solution=expected_modules()
    (DEST/'Challenge.lean').write_text(challenge)
    (DEST/'Solution.lean').write_text(solution)
    config={'challenge_module':'TreeChildDCHardness.Challenge','solution_module':'TreeChildDCHardness.Solution',
        'theorem_names':['TreeChildDCHardnessChallenge.'+n for n,_,_ in TARGETS],
        'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    (DEST/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
    audit='import Lean\nimport TreeChildDCHardness.Main\nimport TreeChildDCHardness.Solution\n\n-- Enforcing transitive audit of every library and Solution declaration.\n'
    audit+=''.join('#print axioms TreeChildDCHardness.'+n+'\n' for n,_,_ in TARGETS)
    audit += '''
open Lean Elab Command

elab "#auditTreeChildDCHardness" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`TreeChildDCHardness).isPrefixOf moduleName && moduleName != `TreeChildDCHardness.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditTreeChildDCHardness
'''
    (ROOT/'lean/scripts/Audit.lean').write_text(audit)
    print(json.dumps({'palomar_targets':len(TARGETS),'status':'generated'}))
if __name__=='__main__':main()
