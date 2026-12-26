#!/usr/bin/env python3
"""Generate an independent Challenge and matching Solution from canonical sources."""
from pathlib import Path
import argparse, json, re
L = Path(__file__).resolve().parents[1]
TARGETS = [
 ('Basic','four_vertex_contrast','p b δ hp','Lemma 2.1'),
 ('Basic','degreeVariance_eq','p b δ hp','Lemma 2.1'),
 ('Basic','variance_pos_of_nonuniform','p b δ hp hpos hδ hnon','Lemma 2.1'),
 ('Basic','nonuniform_beta_inverse','p b δ hp hpos hδ hnon','Theorem 1.1'),
 ('Basic','centered_wedge_beta','p b δ','Lemma 2.2'),
 ('Basic','centered_triangle_beta','p b δ','Lemma 2.2'),
 ('Basic','centered_star_beta','p b δ k','Lemma 2.2'),
 ('Basic','centered_wedge_pos','p b δ hpos hδ','Lemma 2.2'),
 ('Basic','delta_inverse','p b δ hpos hδ','Lemma 2.2'),
 ('Uniform','variance_zero_iff_uniform','p b δ hp hpos hδ','Theorem 1.1'),
 ('Uniform','uniform_cycles','p b δ t hp hu ht','Lemma 2.3'),
 ('Uniform','uniform_inverse','p b δ hp hpos hδ hcard hu','Lemma 2.3'),
 ('AtomicMoments','support_recovered','w x v y s hx hv h','Theorem 3.1'),
 ('AtomicMoments','mass_recovered','w x v y s hx hv h','Theorem 3.1'),
 ('AtomicMoments','proportions_recovered','p q hp hq h','Theorem 3.1'),
 ('Main','four_vertex_recovery','p b δ hp hpos hδ hcard','Theorem 1.1'),
 ('Main','nondegenerate_detected','p b δ hp hpos hδ hcard','Theorem 2.4'),
 ('Main','degenerate_iff','p b δ hp hpos hcard','Theorem 2.4'),
 ('Main','connectivity_identifiable',"p b δ q b' δ' hp hp0 hδ hi hq hq0 hδ' hk hobs",'Theorem 1.1'),
 ('Main','centered_star_inverse','p b δ hδ k','Corollary 3.2'),
 ('Main','full_affiliation_identifiable',"p b δ q b' δ' hp hp0 hδ hi hq hq0 hk hfour hstars",'Corollary 3.2'),
]

def header(module,name):
    s=(L/'AffiliationMoments'/f'{module}.lean').read_text()
    hit=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',s)
    assert hit, name
    end=s.index(' := by',hit.start())
    result = s[hit.start():end]
    if module == 'AtomicMoments':
        result = re.sub(r'(?<!\.)\bmultiplicity\b', 'Atomic.multiplicity', result)
    return result


def canonical():
    blocks=[]
    for filename in ['Defs.lean','AtomicDefs.lean']:
        s=(L/'AffiliationMoments'/filename).read_text()
        s=re.sub(r'^import Mathlib\n','',s)
        blocks.append(s)
    return '\n'.join(blocks)


def targets(solution=False):
    lines=['namespace AffiliationMomentsChallenge','open scoped BigOperators',
           'open AffiliationMoments AffiliationMoments.Atomic','']
    for module,name,args,label in TARGETS:
        lines+=['section',f'/- {label}: {module}.{name} -/']
        if module=='AtomicMoments':
            lines+=['local instance : DecidableEq ℝ := Classical.decEq ℝ',
                    'variable {ι κ : Type*} [Fintype ι] [Fintype κ]']
        else:
            lines+=['variable {ι : Type*} [Fintype ι] [DecidableEq ι]'+
                    (' [Nonempty ι]' if module=='Main' else '')]
        full='AffiliationMoments.'+('Atomic.' if module=='AtomicMoments' else '')+name
        lines += [header(module,name)+' := by',
                  ('  exact '+full+' '+args) if solution else '  sorry',
                  'end','']
    return '\n'.join(lines+['end AffiliationMomentsChallenge',''])


def generated():
    ch='import Mathlib\n'+canonical()+'\n'+targets()
    so='import AffiliationMoments.Main\n\nnoncomputable section\n\n'+targets(True)
    cfg={'challenge_module':'AffiliationMoments.Challenge',
         'solution_module':'AffiliationMoments.Solution',
         'theorem_names':['AffiliationMomentsChallenge.'+x[1] for x in TARGETS],
         'definition_names':[],
         'permitted_axioms':['propext','Quot.sound','Classical.choice'],
         'enable_nanoda':True}
    return {'Challenge.lean':ch,'Solution.lean':so,
            'comparator.json':json.dumps(cfg,indent=2)+'\n'}


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    d=L/'palomar'/'AffiliationMoments'
    for file,content in generated().items():
        path=d/file
        if args.check: assert path.read_text()==content, f'Out of sync: {file}'
        else: path.write_text(content)
    print(f'{len(TARGETS)} target statements and canonical definitions synchronized')

if __name__=='__main__': main()
