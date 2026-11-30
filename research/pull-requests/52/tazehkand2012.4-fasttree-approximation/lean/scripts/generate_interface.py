#!/usr/bin/env python3
"""Regenerate theorem-free independent definitions and the matched interface."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/FastTree'
GEN = '{V : Type*} [Fintype V] [LinearOrder V] '
HIER = GEN + '{H : Hierarchy V} '
RUN = '{n : ℕ} {r : Ranking (Taxon n)} '
# name, extra surrounding binders, arguments, manuscript correspondence
TARGETS = [
 ('sorted_exists', GEN, 'W hs', 'Section 2: a complete sorted edge order exists'),
 ('step_succ', GEN, 'r e t he x y', 'Lemma 1: the unique unordered edge added at a rank'),
 ('output_singletons', GEN, 'r x', 'Lemma 1: actual singleton initialization'),
 ('output_isTree', GEN, 'r', 'Lemma 1: nonempty rooted output hierarchy'),
 ('output_displays_iff', GEN, 'r x y z', 'Lemma 1: exact prefix-connectivity display criterion'),
 ('anchor_weight', '', 'i', 'Theorem 3: anchor-main pair score'),
 ('main_weight', '', 'i j hij', 'Theorem 3: main-main pair score'),
 ('main_witness_weight', '', 'i d', 'Theorem 3: main-witness pair score'),
 ('anchor_witness_weight', '', 'd', 'Theorem 3: anchor-witness pair score'),
 ('witnesses_weight', '', 'd e', 'Theorem 3: witness-witness pair score'),
 ('input_symm', '', 'n x y z', 'Section 4: unordered input-pair symmetry'),
 ('input_distinct', '', 'n x y z h', 'Section 4: all requests have three distinct leaves'),
 ('leaf_union', '', 'n hn v', 'Theorem 3: no unused declared taxa'),
 ('taxon_count', '', 'n', 'Theorem 3: exactly 3n+1 taxa'),
 ('goodLevel_injective', '', 'n', 'Theorem 3: explicit binary caterpillar leaf order'),
 ('input_compatible', '', 'n x y z h', 'Theorem 3: compatibility of every input triplet'),
 ('bulk_rejected', RUN, 'hs k i j hki hij', 'Theorem 3: every run rejects every bulk request'),
 ('booster_displayed', RUN, 'hs i d', 'Theorem 3: every run displays every booster'),
 ('count_bulk', '', 'n', 'Theorem 3: actual bulk enumeration cardinality'),
 ('count_boosters', '', 'n', 'Theorem 3: actual booster enumeration cardinality'),
 ('booster_twice', '', 'n', 'Theorem 3: exact quadratic booster count'),
 ('bulk_six', '', 'n hn', 'Theorem 3: exact cubic bulk count'),
 ('fasttree_score', '', 'r hs', 'Theorem 3: exact every-run score'),
 ('compatible_optimum', '', 'n', 'Theorem 3: explicit optimum against every output hierarchy'),
 ('retained_fraction', '', 'n hn', 'Theorem 3: exact retained-fraction formula'),
 ('unbounded_approximation', '', 'k', 'Corollary 4: all-runs counterexamples to every constant factor'),
 ('least_cluster', HIER, 'ht x y', 'Theorem 2: a least containing cluster is constructed'),
 ('reflective_lca_weight', HIER, 'hH x y hxy C hC hx hy hmin', 'Theorem 2: refined score N+2−2|LCA|'),
 ('reflective_crossing_lower', HIER, 'hH C hC x y u v hx hy hxy hu hv', 'Theorem 2: every crossing pair has strictly lower score'),
 ('reflective_preserved', HIER, 'hH r hs x y z h', 'Theorem 2: every input triplet survives all tie orders'),
 ('reflective_exact', HIER, 'hH r hs x y z', 'Theorem 2: exact equality of full reflected triplet relations'),
 ('exact_reflective_runs', '', 'H hH', 'Theorem 2: nonvacuous existence and exactness of all runs'),
]


def main():
    defs = (LEAN/'FastTree/Defs.lean').read_text()
    independent = defs.replace('namespace FastTree', 'namespace FastTreeChallenge').replace(
        'end FastTree', 'end FastTreeChallenge')
    declarations = {}
    for file in (LEAN/'FastTree').glob('*.lean'):
        for match in re.finditer(r'^theorem\s+(\w+)\b([\s\S]*?)\s:=', file.read_text(), re.M):
            declarations[match[1]] = match[2].strip()
    start = '\n\nnamespace FastTreeChallenge\n\nopen Finset\nopen scoped BigOperators\n\n'
    challenge = independent + start
    solution = independent.replace('import Mathlib', 'import FastTree.Main', 1) + start
    for name, context, args, note in TARGETS:
        header = f'/-- {note}. -/\ntheorem {name} {context}{declarations[name]} := by\n'
        challenge += header + '  sorry\n\n'
        solution += header + f'  exact FastTree.{name} {args}\n\n'
    challenge += 'end FastTreeChallenge\n'
    solution += 'end FastTreeChallenge\n'
    (PAL/'Challenge.lean').write_text(challenge)
    (PAL/'Solution.lean').write_text(solution)
    names = ['FastTreeChallenge.'+x[0] for x in TARGETS]
    comparator = {'challenge_module': 'FastTree.Challenge', 'solution_module': 'FastTree.Solution',
                  'theorem_names': names, 'definition_names': [],
                  'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    (PAL/'comparator.json').write_text(json.dumps(comparator, indent=2)+'\n')
    audit = 'import FastTree.Main\n\n/- Optional axiom audit commands; not executed for this draft. -/\n'
    audit += ''.join('#print axioms FastTree.'+x[0]+'\n' for x in TARGETS)
    (LEAN/'scripts/Audit.lean').write_text(audit)
    metadata = {
      'version': 'v0.4',
      'project': {'name': 'FastTree: reflective exactness and compatible approximation obstruction',
        'description': 'Question tazehkand2012.4. The published static refined-closeness heuristic exactly recovers every reflective input, for every tie order, but has no constant approximation factor even on compatible input. Exact finite-N general worst case remains open. Source-reviewed Lean draft; not compiled.',
        'authors': ['The-Anh Vu-Le'], 'license': 'Apache-2.0', 'responsible_maintainers': ['The-Anh Vu-Le']},
      'classification': {'arxiv': ['cs.DS', 'q-bio.PE'], 'msc2020': ['68R10', '05C05', '92D15']},
      'sources': [
        {'title': 'Static refined closeness in FastTree: exactness on reflective data and unbounded loss on compatible inputs',
         'authors': ['The-Anh Vu-Le'], 'type': 'original-proof', 'location': 'docs/paper.tex',
         'relationship': 'other', 'note': 'Accompanying AI-assisted draft; no independent human review or publication-priority certification.'},
        {'title': 'New heuristics for rooted triplet consistency',
         'authors': ['Soheil Jahangiri Tazehkand', 'Seyed Naser Hashemi', 'Hadi Poormohammadi'],
         'id': 'doi:10.3390/a6030396', 'type': 'article',
         'location': 'Algorithms 6(3) (2013), 396–406; Algorithm 1, p. 400; Section 5 item 4',
         'relationship': 'background',
         'note': 'Primary source of the exact static +1/−1/−1 scoring, one-time pair sorting, union algorithm, and open approximation question. Its unrefined reflective correctness discussion is credited.',
         'author_endorsement': 'not-contacted'},
        {'title': 'New heuristics on rooted triplet consistency',
         'authors': ['Soheil Jahangiri Tazehkand', 'Seyed Naser Hashemi', 'Hadi Poormohammadi'],
         'id': 'arxiv:1205.3532', 'type': 'article',
         'location': '2012 preprint, revised 2013; Section 5 item 4', 'relationship': 'background',
         'note': 'Source attached to catalogue question tazehkand2012.4.', 'author_endorsement': 'not-contacted'}],
      'related_formalizations': [],
      'status': {'scope': 'All finite claims in Theorems 2–3 and Corollary 4, plus the rank/prefix hierarchy content of Lemma 1. Exact static score definitions, finite sorted orders, explicit input and compatibility, every tie order, actual cardinality sums, least-cluster construction, and exact reflective triplet equality. Source-reviewed uncompiled draft. General finite-N worst-case approximation is not settled.',
                 'sorry_count': 0, 'sorry_in_definitions': 0},
      'automation': {'methods': [{'method': 'agent', 'models': ['GPT-6 Astra Pro'],
        'framework': 'OpenAI Codex', 'tool_setup': 'One research agent constructed the obstruction and full refined reflective proof, wrote Lean draft and literal algorithm/checker. Parent and independent alignment agents reviewed mathematical scope and Lean source.',
        'cost': {'wall_time': 'not tracked', 'spend_usd': 'not tracked', 'hardware': 'container'},
        'prompting_notes': 'Continue with other theoretical hardness/algorithm questions and deliver a paper, matching Lean draft, and Palomar-ready package. Compilation explicitly waived.'}],
        'spend_usd': 'not tracked', 'notes': 'No Lean, Comparator, NanoDa execution or Palomar submission is claimed.'},
      'fidelity': {'divergences': 'The formal model uses nonempty finite descendant-cluster hierarchies and an actual permutation of all unordered pairs. Output is the family of connected components over every edge prefix. Standard graph-tree/hierarchy equivalence and the elementary mutable union-find implementation correspondence are proved/explained in prose rather than implemented in Lean. Runtime analysis and Python implementation are external. Main finite mathematical results have matching proof source; kernel validation is pending.'},
      'review': {'status': 'agent-reviewed',
        'reviewers': ['OpenAI Codex research agent', 'OpenAI Codex parent agent', 'OpenAI Codex independent alignment research agent'],
        'notes': 'All modules and manuscript received source review. Independent literal checks: 264 family runs, 22,473 family pair weights, 1,068 reflective binary source trees, 4,272 reflective runs, 15,324 LCA weights, all 294 small reflective tie orders, 54 graph-prefix comparisons, seven invalid-input checks. No kernel/comparator execution, independent human review or priority certification.'},
      'alignment': {'namespace': 'FastTreeChallenge', 'statements': [
        {'source': note, 'lean': 'FastTreeChallenge.'+name, 'module': 'FastTree.Solution',
         'status': 'source-reviewed-uncompiled', 'note': 'Proof source supplied; compilation and kernel/comparator validation are pending.'}
        for name, _, _, note in TARGETS]},
      'acknowledgements': 'Lean 4 and Mathlib; the source authors for the open approximation question.'}
    (PAL/'formalization.yaml').write_text(json.dumps(metadata, indent=2, ensure_ascii=False)+'\n')
    manifest = json.loads((LEAN/'lake-manifest.json').read_text())
    manifest['name'] = 'FastTree'
    (LEAN/'lake-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    rows = ['# Paper–Lean declaration map', '',
            'All target declarations have independently copied theorem-free definitions and identical Challenge/Solution headers. All proof files are source-reviewed drafts, uncompiled.', '',
            '| Paper statement | Library declaration | Palomar target |', '|---|---|---|']
    rows += [f'| {note} | `FastTree.{name}` | `FastTreeChallenge.{name}` |' for name, _, _, note in TARGETS]
    rows += ['', 'The hierarchy/graph representation and mutable union-find implementation correspondence are explained in the manuscript. Prefix edge addition, singleton states, output hierarchy and display equivalence are formalized. General finite-N worst-case approximation remains open.', '']
    (ROOT/'docs/theorem-map.md').write_text('\n'.join(rows))
    print(f'Generated {len(TARGETS)} independent Palomar targets.')


if __name__ == '__main__':
    main()
