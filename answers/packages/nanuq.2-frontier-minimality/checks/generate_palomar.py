#!/usr/bin/env python3
"""Generate or check the independent challenge and solution from source theorem signatures."""
from pathlib import Path
import re, json, argparse
ROOT=Path(__file__).resolve().parents[1]
P=ROOT/'lean'
TARGETS={
'outer_codes':'Six corner bitstrings in taxon order',
'base_edge_count':'All three realizations have exactly twelve or fifteen edges',
'frontier_count':'Each realization has the sharp split-system frontier count',
'frontier_color_multiplicities':'Two boundary edges for each incompatible color, one for each trivial color',
'no_outer_chords':'Distinct nonconsecutive boundary corners cannot be joined by a split edge',
'only_three_neighbor_centers':'The two omitted cube states alone have three boundary neighbors',
'only_two_center_choices':'There are exactly two three-spoke completions',
'color_separation':'An edge changes its own split bit and no other split bit',
'cut_partitions':'Deleting a color gives precisely the prescribed two split components',
'nonempty_sides':'Every split has representatives on both sides',
'four_color_intersections':'The three nontrivial split colors are pairwise incompatible',
'separate_tilings':'The two rhombus fillings attach to different alternating boundary corners',
'exact_rhombi':'Every bounded face of either completion has alternating two-color edges',
'core_face_counts':'The three graphs have one, three, three bounded faces',
'planar_proper_crossings_absent':'No two disjoint edges cross properly in the explicit embedding',
'edge_minimal_witness':'The bare cycle has fewer total edges than both quadrangulations',
'five_core_edge_counts':'Five-taxon level-1 bare octagon has 13 total edges, completed quadrangulation 15',
'five_frontier_count':'The five-cycle frontier contains exactly 13 edges',
'five_color_multiplicities':'Four incompatible colours twice, five trivial colours once',
'five_edge_color_sound':'Each of the level-1 split edges changes exactly its own side',
'five_all_color_cuts':'Nine colour cuts realize the five-taxon level-1 split system',
'five_only_two_diagonals':'Only the two listed one-bit diagonals can complete the eight-corner boundary',
'five_inserted_chords_sound':'The added diagonals change only their named coordinate',
'five_exact_rhombi':'Every four-sided face in the completed five-cycle is a split rhombus',
'five_no_proper_crossings':'The five-cycle drawings have no proper edge crossings',
'five_face_count':'One octagonal bounded face versus three rhombus faces',
'five_strict_edge_separation':'Frontier minimum with fewer total edges than the quadrangular minimum'}

def generated():
 defs=(P/'SplitHexagon/Defs.lean').read_text()
 shared=defs.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
 headers={}
 text=(P/'SplitHexagon/Main.lean').read_text()
 for m in re.finditer(r'(?m)^theorem\s+(\w+)\s*([\s\S]*?)\s*:= by',text):
  if m.group(1) in TARGETS:headers[m.group(1)]=f'theorem {m.group(1)} {m.group(2).strip()}'
 assert set(headers)==set(TARGETS),(set(TARGETS)-set(headers))
 challenge='import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n'+shared+'-- END SHARED DEFINITIONS\n\nnamespace SplitHexagonChallenge\nopen SplitHexagon\n\n'
 solution='import SplitHexagon.Main\n\nnamespace SplitHexagonChallenge\nopen SplitHexagon\n\n'
 audit='import SplitHexagon.Main\n\n'
 for n,lab in TARGETS.items():
  challenge+=f'/-- {lab}. -/\n{headers[n]} := by\n  sorry\n\n'
  solution+=f'/-- {lab}. -/\n{headers[n]} := by\n  exact SplitHexagon.{n}\n\n'
  audit+=f'#print axioms SplitHexagon.{n}\n'
 challenge+='end SplitHexagonChallenge\n'
 solution+='end SplitHexagonChallenge\n'
 cmp={'challenge_module':'SplitHexagon.Challenge','solution_module':'SplitHexagon.Solution',
      'theorem_names':['SplitHexagonChallenge.'+n for n in TARGETS],
      'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
 return {P/'palomar/SplitHexagon/Challenge.lean':challenge,
         P/'palomar/SplitHexagon/Solution.lean':solution,
         P/'palomar/SplitHexagon/comparator.json':json.dumps(cmp,indent=2)+'\n',
         P/'scripts/Audit.lean':audit}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
 for path,content in generated().items():
  if args.check:
   assert path.read_text()==content,path
  else:
   path.parent.mkdir(parents=True,exist_ok=True)
   path.write_text(content)
 print(f'PASS: {len(TARGETS)} exact Challenge/Solution target statements and shared definitions.')
if __name__=='__main__':main()
