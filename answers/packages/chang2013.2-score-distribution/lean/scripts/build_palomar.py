#!/usr/bin/env python3
"""Regenerate standalone Challenge/Solution text from source theorem signatures."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
ns = 'ScoreDistribution'
items = [
 ('geneProfile_valid', 'genes', 'Section 1: extraction of valid nonempty gene-fork supports'),
 ('geneProfile_present', 'genes C h', 'Section 1: all gene leaves lie in the species universe'),
 ('lca_depth', 't ht U hne hU', 'Lemma 2: LCA depth as a clade count'),
 ('specs_lca', 't ht p hp hin', 'Lemma 3: the unique separating split'),
 ('duplication_bridge', 't ht p hp hin', 'Proposition 4: exact duplication decomposition'),
 ('loss_bridge', 't ht p hp hin', 'Proposition 4: exact loss decomposition'),
 ('local_pair_nonneg', 'A B hd p hp', 'Proposition 4: local scores are nonnegative'),
 ('score_lca', 't ht F hF hin', 'Proposition 4: standard LCA costs for the entire profile'),
 ('canonical_height_lt', 't ht', 'Lemma 5: finite height bound'),
 ('all_species_trees', 'C t', 'Lemma 5: complete canonical species-tree family'),
 ('inside_eq_sum', 'tip join k C', 'Theorem 6: exact semiring inside sum'),
 ('subset_recurrence', 'tip join C hC hsize', 'Theorem 6: fuel-free subset recurrence'),
 ('weight_monomial', 'F x y t', 'Theorem 6: monomial weight has the score exponents'),
 ('forest_distribution', 'genes C h x y', 'Theorem 1: full histogram for actual multicopy gene forests'),
]
defs = (root/ns/'Defs.lean').read_text()
shared = defs.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
source = '\n'.join((root/ns/f).read_text() for f in ['Bridge.lean','Inside.lean'])
challenge = 'import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n'+shared+'-- END SHARED DEFINITIONS\n\n'
challenge += f'namespace {ns}Challenge\nopen {ns}\nopen scoped BigOperators\n\n'
solution = f'import {ns}\n\nnamespace {ns}Challenge\nopen {ns}\nopen scoped BigOperators\n\n'
for name, args, _ in items:
    m = re.search(r'^theorem '+name+r'\b[\s\S]*? := by',source,re.M)
    if not m: raise ValueError(name)
    sig=m.group(0)
    challenge += sig+'\n  sorry\n\n'
    solution += sig+f'\n  exact {ns}.{name} {args}\n\n'
challenge += f'end {ns}Challenge\n'
solution += f'end {ns}Challenge\n'
out = root/'palomar'/ns
(out/'Challenge.lean').write_text(challenge)
(out/'Solution.lean').write_text(solution)
(out/'comparator.json').write_text(json.dumps({
 'challenge_module': f'{ns}.Challenge', 'solution_module': f'{ns}.Solution',
 'theorem_names':[f'{ns}Challenge.{name}' for name,_,_ in items],
 'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
 'enable_nanoda':True},indent=2)+'\n')
(root/'scripts'/'Audit.lean').write_text('import ScoreDistribution\n\n'+''.join(f'#print axioms {ns}.{n}\n' for n,_,_ in items))
(root/'scripts'/'targets.json').write_text(json.dumps([{'name':n,'source':s} for n,_,s in items],indent=2)+'\n')
