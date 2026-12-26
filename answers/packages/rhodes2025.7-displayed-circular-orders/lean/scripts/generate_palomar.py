#!/usr/bin/env python3
"""Generate independent Palomar definitions and identical target headers.

The Challenge imports Mathlib only. It copies a declared allowlist of bare model
definitions, not the library or proof-producing equivalences. The Solution imports
the library and discharges the same target headers. --check never writes files.
"""
import argparse,json,re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'palomar'/'DisplayedOrder'
SOURCES={m:(ROOT/'DisplayedOrder'/f'{m}.lean').read_text() for m in
         ['Tree','Rotations','Parity','Anchored','Distances']}
START=r'^(?:noncomputable )?(?:def|abbrev|inductive|structure|theorem|instance)\b'
BOUNDARY=re.compile(r'^(?:(?:noncomputable )?(?:def|abbrev|inductive|structure|theorem|instance)|namespace|end|variable|set_option)\b',re.M)

def declaration(module,name):
    source=SOURCES[module]
    p=re.search(START+r'\s+'+re.escape(name)+r'(?=\s|\{|\()',source,re.M)
    if p is None:raise ValueError(f'missing {module}.{name}')
    nxt=BOUNDARY.search(source,p.end())
    block=source[p.start():nxt.start() if nxt else len(source)].rstrip()
    # Comments introducing the next declaration are not part of this declaration.
    block=re.split(r'\n/--',block,maxsplit=1)[0].rstrip()
    return block

def defs(module,names):return '\n\n'.join(declaration(module,n) for n in names)

# These definitions contain no calls to any target proof. In particular,
# difference/fromComponent/affineEquiv and the normalization/reflection proof
# objects are deliberately absent: their bodies depend on proved helper lemmas.
MODELS='''import Mathlib

-- BEGIN GENERATED INDEPENDENT DEFINITIONS
namespace DisplayedOrder
'''+declaration('Tree','Tree')+'''

namespace Tree
variable {L K V : Type}
'''+defs('Tree',['leaves','count','word','prune','optionWord','shape4','vertices'])+'''
end Tree
'''+defs('Rotations',['Q','Taxon4','quartetIndex','quartetTaxon','side','pairTopology','crosses'])+'''

'''+SOURCES['Rotations'].split('instance (q : Q)',1)[1].split('\ndef allowed',1)[0].join(['instance (q : Q)',''])+'''

'''+defs('Rotations',['allowed','Frame','base4','frame4','bits3','Edge','Meets','Check','Check.valid','reduced','getFrame','edgeFor','generated','Admissible','optionMeets'])+'''

variable {V : Type}
'''+defs('Parity',['Connected','componentSetoid','Component','component','Solution','NormalSolution'])+'''

'''+ '\n'.join(line for line in SOURCES['Parity'].splitlines() if line.startswith('noncomputable instance '))+'''

'''+declaration('Parity','SignedWalk')+'''

'''+defs('Anchored',['anchoredTree','anchoredWord','SameAnchoredCircle'])+'''

open scoped BigOperators
'''+defs('Distances',['quartetDistance','fourSum','pendantSum','mass','meanDistance','commonSum','MaximumIndex'])+'''
end DisplayedOrder
-- END GENERATED INDEPENDENT DEFINITIONS
'''

# source module, original theorem, wrapper identifier, proof application, paper
TARGETS=[
 ('Tree','prune_word','tree_prune_word','DisplayedOrder.Tree.prune_word f b t','Lemma 3.2: pruning commutes with rotation'),
 ('Tree','complement_word','tree_complement_word','DisplayedOrder.Tree.complement_word b t','Lemma 3.4: complement is reversal'),
 ('Tree','four_shape','tree_four_shape','DisplayedOrder.Tree.four_shape z h','Theorem 3.3: exhaustive four-leaf shapes'),
 ('Tree','word_eq_iff','tree_word_eq_iff','DisplayedOrder.Tree.word_eq_iff t hn f g','Lemma 3.4: literal word injectivity'),
 ('Rotations','finite_rotation_table','finite_rotation_table','DisplayedOrder.finite_rotation_table','Theorem 3.3: finite rotation table'),
 ('Rotations','four_rotation','four_rotation','DisplayedOrder.four_rotation z h hn f hf b q','Theorem 3.3: literal four-leaf reduction'),
 ('Rotations','rotation_reduction','rotation_reduction','DisplayedOrder.rotation_reduction v0 t cs hc b','Theorem 3.3: arbitrary finite quartet constraints'),
 ('Anchored','anchored_rotation_reduction','anchored_rotation_reduction','DisplayedOrder.anchored_rotation_reduction anchor v0 t cs hc b','Theorem 3.3: anchored circular-order reduction'),
 ('Anchored','same_circle_iff','same_circle_iff','DisplayedOrder.same_circle_iff t hn cover f g','Lemma 3.4: exact global reflection ambiguity'),
 ('Anchored','normalized_circle_injective','normalized_circle_injective','DisplayedOrder.normalized_circle_injective t hn cover es v0 f g h','Lemma 3.4: normalized assignments are distinct circles'),
 ('Parity','count_solutions','count_solutions','DisplayedOrder.count_solutions es f','Theorem 4.1: exactly two to the component count solutions'),
 ('Parity','count_normalized','count_normalized','DisplayedOrder.count_normalized es v0 f','Theorem 4.1: reflection quotient count'),
 ('Parity','odd_cycle_obstruction','odd_cycle_obstruction','DisplayedOrder.odd_cycle_obstruction es u h','Theorem 4.1: odd closed walk excludes all solutions'),
 ('Distances','quartet_four_sum','quartet_four_sum','DisplayedOrder.quartet_four_sum q j p t','Lemma 5.1: literal quartet distances'),
 ('Distances','mean_four_sum','mean_four_sum','DisplayedOrder.mean_four_sum w len top pendant j','Lemma 5.1: exact finite-mixture identity'),
 ('Distances','mass_zero_iff','mass_zero_iff','DisplayedOrder.mass_zero_iff w len top hw hl j','Lemma 5.1: zero mass iff topology absent'),
 ('Distances','maximum_iff_absent','maximum_iff_absent','DisplayedOrder.maximum_iff_absent w len top pendant hw hl missing hm j','Lemma 5.1 and Theorem 5.2: maxima identify absent topologies'),
 ('Distances','concentrated_violation','concentrated_violation','DisplayedOrder.concentrated_violation w g i0 M r eta hw hsum hg0 hgood hM hw0','Proposition 5.3: concentration estimate'),
 ('Distances','explicit_violation','explicit_violation','DisplayedOrder.explicit_violation M r hM hr','Proposition 5.3: explicit strictly negative bound'),
 ('Distances','bernoulli_survival','bernoulli_survival','DisplayedOrder.bernoulli_survival eta h0 h1 r','Proposition 5.3: switching survival bound'),
 ('Distances','four_sum_error','four_sum_error','DisplayedOrder.four_sum_error d observed eta h j','Proposition 5.4: pair-error to four-point error'),
 ('Distances','robust_absence_test','robust_absence_test','DisplayedOrder.robust_absence_test s observed m K eta mu tau heta hmu hs hm hz herr htlo hthi j','Proposition 5.4: exact threshold classification'),
]

def target_header(module,name,wrapper):
    block=declaration(module,name)
    return block.split(':=',1)[0].rstrip().replace('theorem '+name,'theorem '+wrapper,1)

def outputs():
    context='''
open DisplayedOrder DisplayedOrder.Tree
open scoped BigOperators
namespace DisplayedOrderChallenge
variable {L K V : Type}

'''
    challenge=MODELS+context
    solution='import DisplayedOrder.Main\n'+context
    for module,name,wrapper,proof,_ in TARGETS:
        h=target_header(module,name,wrapper)
        challenge+=h+' := by\n  sorry\n\n'
        solution+=h+' := by\n  exact '+proof+'\n\n'
    challenge+='end DisplayedOrderChallenge\n'
    solution+='end DisplayedOrderChallenge\n'
    comparator={'challenge_module':'DisplayedOrder.Challenge','solution_module':'DisplayedOrder.Solution',
      'theorem_names':['DisplayedOrderChallenge.'+t[2] for t in TARGETS],
      'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    audit='import DisplayedOrder.Main\n\n'+'\n'.join('#print axioms '+('DisplayedOrder.Tree.' if m=='Tree' else 'DisplayedOrder.')+n for m,n,*_ in TARGETS)+'\n'
    return {OUT/'Challenge.lean':challenge,OUT/'Solution.lean':solution,
            OUT/'comparator.json':json.dumps(comparator,indent=2)+'\n',ROOT/'scripts'/'Audit.lean':audit,
            OUT/'targets.json':json.dumps([{'module':m,'source':n,'target':w,'paper':p} for m,n,w,_,p in TARGETS],indent=2)+'\n'}

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--check',action='store_true');args=parser.parse_args()
    bad=[]
    for path,text in outputs().items():
        if args.check:
            if not path.exists() or path.read_text()!=text:bad.append(str(path.relative_to(ROOT)))
        else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text)
    if bad:raise SystemExit('Generated files differ: '+', '.join(bad))
    print(('Checked' if args.check else 'Generated')+f' {len(TARGETS)} independent Palomar targets; no Lean invocation.')

if __name__=='__main__':main()
