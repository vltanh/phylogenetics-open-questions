#!/usr/bin/env python3
"""Generate/check literal independent Challenge and Solution declarations.

Definitions are copied, not imported from the proof library, into Challenge.
The Challenge deliberately has one `sorry` per target. The Solution replays each
literal signature and applies the corresponding actual proof-library theorem.
This is a static interface audit; it does not run Lean or the Comparator.
"""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 'depth_times_mass_le_one','depth_pointwise','expected_depth_bound',
 'total_clade_mass','total_clade_mass_bound','disjoint_clade_mass_bound',
 'monochromatic_far_sides_compatible','common_boundary_vertex',
 'endpoint_union','reanchor_product','reanchor_low_cut',
 'second_clades_disjoint','no_nested_pair_mass_bound','pair_mass_bound','pair_mass_quantitative',
 'three_branch_family_bound','cut_ge_two_sub_deficit','singleton_deficit_bound',
 'cycle_from_two_classes_remainder','cycle_from_two_classes','cycle_ratio_bound','cycle_epsilon','cycle_ratio_tendsto',
 'weighted_deficit_bound','weighted_class_cut_bound','weighted_split_certificate',
]
# Explicit argument order, including implicit variables inferred from named data.
ARGS={
 'depth_times_mass_le_one':'r', 'depth_pointwise':'d h',
 'expected_depth_bound':'A h', 'total_clade_mass':'A', 'total_clade_mass_bound':'A h',
 'disjoint_clade_mass_bound':'A F hd',
 'monochromatic_far_sides_compatible':'X A B L R hX hA hB hAR hBL',
 'common_boundary_vertex':'I X S B hsub hne hinc hsep hhelly',
 'endpoint_union':'S U V M hc hU hV hm', 'reanchor_product':'a b w p q hw hp hq',
 'reanchor_low_cut':'S U V M a b w p q hc hU hV hm hw hp hq',
 'second_clades_disjoint':'X A B R hi hU hV hV\' hR hR\' hne',
 'no_nested_pair_mass_bound':'A B R hi',
 'pair_mass_bound':'X A B R hi', 'pair_mass_quantitative':'X A B R hi n h hN',
 'three_branch_family_bound':'X A B C RAB RBC RCA hAB hBC hCA n h hN s hs',
 'cut_ge_two_sub_deficit':'w', 'singleton_deficit_bound':'w hw',
 'cycle_from_two_classes_remainder':'n h F d₁ d₂ d₃ η hscore h1 h2 h3',
 'cycle_from_two_classes':'n h F d₁ d₂ d₃ hscore h1 h2 h3',
 'cycle_ratio_bound':'n h hn F hF', 'cycle_epsilon':'n h hn F ε hF hu he1 he2',
 'cycle_ratio_tendsto':'F hl hu',
 'weighted_deficit_bound':'I δ weight a C hδ hweight ha hC',
 'weighted_class_cut_bound':'I w weight a C hweight hmax ha hC',
 'weighted_split_certificate':'K I w weight a C F hweight hmax ha hC hscore',
}
def signature(name,text):
 m=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',text)
 if m is None:raise ValueError(name)
 p=text.index(':= by',m.start())
 return text[m.start():p].rstrip()

def build():
 defs=(ROOT/'CycleBME/Defs.lean').read_text()
 main=(ROOT/'CycleBME/Main.lean').read_text()
 challenge=defs+ '\nnamespace CycleBMEChallenge\nopen CycleBME\nopen scoped BigOperators\nnoncomputable section\n\n'
 solution='import CycleBME.Main\n\nnamespace CycleBMEChallenge\nopen CycleBME\nopen scoped BigOperators\nnoncomputable section\n\n'
 for name in TARGETS:
  sig=signature(name,main)
  challenge+=sig+' := by\n  sorry\n\n'
  solution+=sig+' := by\n  exact CycleBME.'+name+' '+ARGS[name]+'\n\n'
 challenge+='end\nend CycleBMEChallenge\n'
 solution+='end\nend CycleBMEChallenge\n'
 cfg={'challenge_module':'CycleBME.Challenge','solution_module':'CycleBME.Solution',
      'theorem_names':['CycleBMEChallenge.'+n for n in TARGETS],
      'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
 return {'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(cfg,indent=2)+'\n'}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
 p=ROOT/'palomar/CycleBME'
 for name,text in build().items():
  if a.check:
   if (p/name).read_text()!=text:raise SystemExit('interface drift: '+name)
  else:(p/name).write_text(text)
 # The development and Solution must contain no proof admissions or custom axioms.
 for q in [* (ROOT/'CycleBME').glob('*.lean'),p/'Solution.lean']:
  text=q.read_text()
  text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
  text=re.sub(r'--[^\n]*','',text)
  if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text):
   raise SystemExit('forbidden proof-source token in '+str(q))
 print(f'{len(TARGETS)} literal signatures, copied definitions, and proof-source admission scan passed')
if __name__=='__main__':main()
