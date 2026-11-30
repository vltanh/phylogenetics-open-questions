#!/usr/bin/env python3
"""Generate/check independent Palomar definitions and identical target headers."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Rooting','rootSides_sdiff','hG he hf','Proposition 2.1: full literal split difference'),
    ('Rooting','edgeLoss_formula','he hf','Proposition 2.1: ancestor-incidence formula'),
    ('Merging','attachment_distance',"hE hF he he' hf hf'",'Corollary 2.3: exact two-block FN'),
    ('Merging','merger_diameter','hE hF hne hnf','Corollary 2.3: exact fixed-constraint diameter'),
    ('Merging','merge_restrict_left','hE he','Proposition 2.2: left constraint recovery'),
    ('Merging','merge_restrict_right','hF hf','Proposition 2.2: right constraint recovery'),
    ('Merging','candidates_card','hE hF','Proposition 2.2: distinct merger count'),
    ('Merging','binary_degradation_bound',"hE hF ha hb hEc hFc he he' hf hf'",'Theorem 3.1: universal bound'),
    ('Merging','merge_centroid','hE hF he hf hUk hVk s','Lemma 4.1: unique centroid'),
    ('Caterpillar','catEdges_hierarchy','hm','Theorem 3.1: literal caterpillar hierarchy'),
    ('Caterpillar','catEdges_card','m','Theorem 3.1: binary cardinality'),
    ('Caterpillar','caterpillar_distance','hm','Theorem 3.1: endpoint distance'),
    ('Caterpillar','sharp_degradation','hm hr','Theorem 3.1: attainment at every two block sizes'),
    ('Iteration','centroid_step_singleton','hE hF hUk hVk hG hT','Theorem 4.2: unique step output'),
    ('Iteration','persistent_fixed_guide','hE hF hUk hVk hG T h0 hstep','Theorem 4.2: every optimizer execution'),
    ('Iteration','caterpillar_iterations','hm T h0 hstep','Corollary 4.3: maximal error at every iterate'),
    ('Iteration','extremalSequence_valid','hm','Corollary 4.3: explicit nonvacuous execution'),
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
    defs = (ROOT/'GuideDegradation/Defs.lean').read_text()
    challenge = defs + '\nnamespace GuideDegradationChallenge\nopen GuideDegradation Finset\n'
    solution = 'import GuideDegradation.Main\n\nnamespace GuideDegradationChallenge\nopen GuideDegradation Finset\n'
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
                'module':'GuideDegradation.'+m,'proof_status':'source-reviewed, uncompiled draft'}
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
    print(f'{len(TARGETS)} independent targets; exact definitions and signatures '+('checked.' if args.check else 'written.'))


if __name__=='__main__': main()
