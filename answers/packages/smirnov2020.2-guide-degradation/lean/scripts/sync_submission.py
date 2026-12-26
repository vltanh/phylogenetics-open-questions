#!/usr/bin/env python3
"""Generate/check comparison targets from the shared definitions and proof headers."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Rooting','rootSides_sdiff','hG he hf','Proposition 2.1, full literal split difference'),
    ('Rooting','edgeLoss_formula','he hf','Proposition 2.1, ancestor-incidence formula'),
    ('Merging','attachment_distance',"hE hF he he' hf hf'",'Corollary 2.3, exact two-block FN'),
    ('Merging','merger_diameter','hE hF hne hnf','Corollary 2.3, exact fixed-constraint diameter'),
    ('Merging','merge_restrict_left','hE he','Proposition 2.2, left constraint recovery'),
    ('Merging','merge_restrict_right','hF hf','Proposition 2.2, right constraint recovery'),
    ('Merging','candidates_card','hE hF','Proposition 2.2, distinct merger count'),
    ('Merging','binary_degradation_bound',"hE hF ha hb hEc hFc he he' hf hf'",'Theorem 3.1, universal bound'),
    ('Merging','merge_centroid','hE hF he hf hUk hVk s','Lemma 4.1, unique centroid'),
    ('Caterpillar','catEdges_hierarchy','hm','Theorem 3.1, literal caterpillar hierarchy'),
    ('Caterpillar','catEdges_card','m','Theorem 3.1, binary cardinality'),
    ('Caterpillar','caterpillar_distance','hm','Theorem 3.1, endpoint distance'),
    ('Caterpillar','sharp_degradation','hm hr','Theorem 3.1, attainment at every two block sizes'),
    ('Iteration','centroid_step_singleton','hE hF hUk hVk hG hT','Theorem 4.2, unique step output'),
    ('Iteration','persistent_fixed_guide','hE hF hUk hVk hG T h0 hstep','Theorem 4.2, every optimizer execution'),
    ('Iteration','caterpillar_iterations','hm T h0 hstep','Corollary 4.3, maximal error at every iterate'),
    ('Iteration','extremalSequence_valid','hm','Corollary 4.3, explicit nonvacuous execution'),
    ('Four','segment_size','k p a b hb','Theorem 5.1, sizes of half-open position intervals'),
    ('Four','spine_size','k hk p','Theorem 5.1, distinct oriented split count'),
    ('Four','segment_is_block','k p b','Theorem 5.1, extraction of the prescribed blocks'),
    ('Four','forced_centroids','k hk p','Theorem 5.1, unique balanced indices'),
    ('Four','block_traces','k p b','Theorem 5.1, restrictions to each block'),
    ('Four','no_blending','k p s hs b c hb hc','Theorem 5.1, at most one split block'),
    ('Four','no_shared_split','k hk','Theorem 5.1, disjoint internal split families'),
    ('Four','full_loss','k hk','Theorem 5.1, maximal loss in both directions'),
    ('Four','guide_selected','k hk C hC R','Theorem 5.1, uniqueness for every allowed candidate family'),
    ('Four','block_run_valid','k hk i','Theorem 5.1, explicit execution'),
    ('Four','complete_degradation','k hk T h0 hstep i','Theorem 5.1, persistent complete degradation'),
]


def source_header(module, name):
    text = (ROOT/'GuideDegradation'/f'{module}.lean').read_text()
    match = re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by',text,re.M)
    if not match: raise ValueError((module,name,'missing theorem'))
    return match.group()[:-len(' := by')]


def variables(module):
    text = (ROOT/'GuideDegradation'/f'{module}.lean').read_text()
    return '\n'.join(re.findall(r'^variable[^\n]*(?:\n  [^\n]*)*',text,re.M))


def generated():
    challenge = ('module\npublic import GuideDegradation.FourDefs\n\n@[expose] public section\n'
                 'namespace GuideDegradationChallenge\nopen GuideDegradation Finset\n')
    solution = 'module\npublic import GuideDegradation.Main\n\n@[expose] public section\nnamespace GuideDegradationChallenge\nopen GuideDegradation Finset\n'
    for module,name,args,source in TARGETS:
        prefix = '\nsection\n'+variables(module)+'\n\n'
        header = source_header(module,name)
        challenge += prefix+header+' := by\n  sorry\n\nend\n'
        solution += prefix+header+' := by\n  exact GuideDegradation.'+name+' '+args+'\n\nend\n'
    challenge += '\nend GuideDegradationChallenge\n'
    solution += '\nend GuideDegradationChallenge\n'
    config = {'challenge_module':'GuideDegradation.Challenge','solution_module':'GuideDegradation.Solution',
              'theorem_names':['GuideDegradationChallenge.'+x[1] for x in TARGETS],
              'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
              'enable_nanoda':True}
    mapping = [{'source':s,'lean':'GuideDegradationChallenge.'+n,'library':'GuideDegradation.'+n,
                'module':'GuideDegradation.'+m,'proof_status':'verified'}
               for m,n,args,s in TARGETS]
    return {'palomar/GuideDegradation/Challenge.lean':challenge,
            'palomar/GuideDegradation/Solution.lean':solution,
            'palomar/GuideDegradation/comparator.json':json.dumps(config,indent=2)+'\n',
            'palomar/GuideDegradation/statement-map.json':json.dumps(mapping,indent=2)+'\n'}


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    for rel,content in generated().items():
        path = ROOT/rel
        if args.check:
            assert path.read_text() == content, f'Out of sync: {rel}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True); path.write_text(content)
    if args.check:
        proof_files = list((ROOT/'GuideDegradation').glob('*.lean'))+[ROOT/'palomar/GuideDegradation/Solution.lean']
        for path in proof_files:
            text = re.sub(r'/\*[\s\S]*?\*/','',path.read_text())
            text = re.sub(r'--[^\n]*','',text)
            assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text), path
    print('Proof interfaces checked.' if args.check else 'Proof interfaces written.')


if __name__=='__main__': main()
