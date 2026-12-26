#!/usr/bin/env python3
"""Generate exact statement targets and metadata; --check detects source drift.

This is a source packaging step, not a Lean elaborator or proof checker.
"""
from pathlib import Path
import argparse
import json
import re
import yaml

ROOT = Path(__file__).resolve().parents[1]
NS = 'TimeConsistentEnumeration'
EVENT_CONTEXT = 'variable {V L S P : Type*} [DecidableEq L]\nopen TimeConsistentEnumeration.EventGraph\n'
CODE_CONTEXT = 'variable {A T : Type*} [DecidableEq A] [DecidableEq T]\n'
OWNER_CONTEXT = 'variable {A : Type*} [DecidableEq A]\nvariable (B : Finset (Finset A)) (code : Finset A → ℕ)\n'

TARGETS = [
    dict(module='EventGraph', name='actual_conditioning', scope='EventGraph.',
         context=EVENT_CONTEXT, args='g s hab hac hbc',
         source='Positive-triple conditioning in the actual auxiliary-graph model'),
    dict(module='EventGraph', name='many_conditioning', scope='EventGraph.',
         context=EVENT_CONTEXT, args='g s qs',
         source='Conditioning by an arbitrary finite list of species triples'),
    dict(module='EventGraph', name='extension_iff', scope='EventGraph.',
         context=EVENT_CONTEXT, args='g species binary qs',
         source='Reduction of required-triple extension to ordinary GTC'),
    dict(module='Main', name='species_code_enumeration', scope='',
         context=CODE_CONTEXT,
         args='alphabet trees code feasible depth hcodes hinj constraints hrepresentation decidePrefix hdecision w',
         source='Exact and unique enumeration of feasible complete tree codes'),
    dict(module='CodeBridge', name='codePossible_oracle_of_constraints', scope='',
         context=CODE_CONTEXT,
         args='alphabet trees code feasible depth hcodes constraints hrepresentation decidePrefix hdecision p n',
         source='Supporting bridge from displayed prefix constraints to finite suffix semantics'),
    dict(module='Ownership', name='owner_interval', scope='',
         context=OWNER_CONTEXT, args='B code hb hhk hkb',
         source='Canonical-owner stability throughout a refinement interval'),
    dict(module='Ownership', name='goodDeletion_downward', scope='',
         context=OWNER_CONTEXT, args='B code feasible hup hd hed',
         source='Hereditary valid contraction sets'),
    dict(module='Main', name='hierarchy_enumeration', scope='',
         context='', args='B code hinj feasible h hext hup',
         source='Exact unique cover of all feasible hierarchies by feasible binary owners'),
]


def signature(t):
    src = (ROOT / 'lean' / NS / (t['module'] + '.lean')).read_text()
    match = re.search(r'^theorem\s+' + re.escape(t['name']) + r'\b[\s\S]*?:= by', src, re.M)
    assert match, t['name']
    return match.group(0).removesuffix(':= by').rstrip()


def target_file(solution):
    imports = f'import {NS}.Main\n' if solution else f'import {NS}.EventDefs\n'
    out = [imports, f'namespace {NS}Challenge\nopen {NS}\n']
    for i, t in enumerate(TARGETS):
        out.extend([f'\nsection Target{i}\n', t['context'], '\n', signature(t), ' := by\n  '])
        if solution:
            out.append(f'exact {NS}.{t["scope"]}{t["name"]} {t["args"]}\n')
        else:
            out.append('sorry\n')
        out.append(f'\nend Target{i}\n')
    out.append(f'\nend {NS}Challenge\n')
    return ''.join(out)


def metadata():
    return {
        'version': 'v0.4',
        'project': {
            'name': 'Enumerating all time-consistent species trees',
            'description': 'Positive-triple conditioning of event-labelled gene trees, exact complete-code enumeration, and canonical owned contractions. The paper derives polynomial-delay, polynomial-space enumeration of all rooted species topologies, including unresolved trees, using the published GTC and BUILD algorithms.',
            'authors': ['The-Anh Vu-Le'], 'license': 'Apache-2.0',
            'responsible_maintainers': ['The-Anh Vu-Le'],
        },
        'classification': {'arxiv': ['q-bio.PE', 'math.CO'], 'msc2020': ['92D15', '68Q25', '05C05']},
        'sources': [
            {'title': 'Enumerating all time-consistent species trees', 'authors': ['The-Anh Vu-Le'],
             'type': 'original-proof', 'location': 'docs/paper.pdf', 'relationship': 'other',
             'note': 'Research draft. Its logical model and numbered statements are matched by the supplied source proofs. RAM bounds and cited background algorithms are explicitly outside the Lean targets.'},
            {'title': 'Reconstruction of time-consistent species trees', 'authors': ['Manuel Lafond', 'Marc Hellmuth'],
             'id': 'doi:10.1186/s13015-020-00175-0', 'type': 'article',
             'location': 'Algorithms for Molecular Biology 15, 16 (2020)', 'relationship': 'background',
             'note': 'Source question lafond2020.1; event model, A1–A4 characterization, refinement closure and cubic GTC algorithm are credited background contracts.',
             'author_endorsement': 'not-contacted'},
            {'title': 'From event-labeled gene trees to species trees',
             'authors': ['Maribel Hernandez-Rosales', 'Marc Hellmuth', 'Nicolas Wieseke',
                         'Katharina T. Huber', 'Vincent Moulton', 'Peter F. Stadler'],
             'id': 'doi:10.1186/1471-2105-13-S19-S6', 'type': 'article',
             'location': 'BMC Bioinformatics 13 (Suppl 19), S6 (2012)', 'relationship': 'background',
             'note': 'Theorem 9 realizes a prescribed triple set using speciation gadgets and a duplication root.'},
            {'title': 'Reconstruction of rooted trees from subtrees', 'authors': ['Meei Pyng Ng', 'Nicholas C. Wormald'],
             'id': 'doi:10.1016/0166-218X(95)00074-2', 'type': 'article',
             'location': 'Discrete Applied Mathematics 69, 19–31 (1996)', 'relationship': 'background',
             'note': 'Enumeration of rooted trees under prescribed subtree-display constraints.'},
            {'title': 'Inferring a Tree from Lowest Common Ancestors with an Application to the Optimization of Relational Expressions',
             'authors': ['Alfred V. Aho', 'Yehoshua Sagiv', 'Thomas G. Szymanski', 'Jeffrey D. Ullman'],
             'id': 'doi:10.1137/0210030', 'type': 'article', 'relationship': 'background',
             'location': 'SIAM Journal on Computing 10(3), 405–421 (1981)',
             'note': 'Classical BUILD compatibility/construction background; not reproved as a Lean algorithm in this package.'},
        ],
        'related_formalizations': [],
        'status': {
            'scope': 'The finite targets cover concrete event-graph attachment, finite conditioning, exact prefix enumeration and canonical hierarchy ownership. All eight passed the pinned build and default-kernel Comparator. The published GTC and BUILD algorithms, standard rooted-triple representation, RAM complexity and optional leaf-insertion acceleration are outside the formal targets. NanoDa replay remains pending.',
            'sorry_count': 0, 'sorry_in_definitions': 0,
        },
        'automation': {
            'methods': [{'method': 'agent', 'models': ['GPT-6 Astra Pro'], 'framework': 'OpenAI Codex',
                         'tool_setup': 'Parallel agents developed and reviewed the mathematics, Lean proofs and independent checks. The integration review ran the pinned build, axiom audit, default-kernel Comparator and Python checks.',
                         'cost': {'wall_time': 'not tracked', 'spend_usd': 'not tracked', 'hardware': 'shared container'},
                         'prompting_notes': 'Select untouched theoretical GDL questions, strengthen in the original model, and provide one directory and PR per question with matching paper/Lean draft and Palomar package.'}],
            'notes': 'The maintainer directed the task; agents drafted and reviewed the artifacts. No human line-by-line verification or original-author endorsement is claimed.',
        },
        'fidelity': {'divergences': 'No intended divergence between the numbered logical paper statements and source targets. The formal statements explicitly expose cited background contracts. The runtime derivation and faster prototype are not claimed as Lean runtime theorems.'},
        'review': {'status': 'agent-reviewed', 'reviewers': ['producing Codex agent', 'root Codex agent', 'independent research agent'],
                   'notes': 'The integration review checked 339 declarations for nonstandard axioms. All eight targets passed default-kernel Comparator. Finite literal-map comparisons, duplicate-free outputs, source alignment, metadata schema, archive integrity and PDF layout were checked.'},
        'alignment': {
            'namespace': NS + 'Challenge',
            'statements': [dict(source=t['source'], lean=NS + 'Challenge.' + t['name'],
                                module=NS + '.Solution', status='kernel-verified') for t in TARGETS],
        },
        'acknowledgements': 'Lean 4, Mathlib, and the authors of the GTC and BUILD algorithms.',
    }


def outputs():
    folder = ROOT / 'lean' / 'palomar' / NS
    cfg = dict(challenge_module=NS + '.Challenge', solution_module=NS + '.Solution',
               theorem_names=[NS + 'Challenge.' + t['name'] for t in TARGETS], definition_names=[],
               permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    audit = f'import {NS}.Main\n\n' + '\n'.join(
        '#print axioms ' + NS + '.' + t['scope'] + t['name'] for t in TARGETS) + '\n'
    return {
        folder / 'Challenge.lean': target_file(False),
        folder / 'Solution.lean': target_file(True),
        folder / 'comparator.json': json.dumps(cfg, indent=2) + '\n',
        folder / 'formalization.yaml': yaml.safe_dump(metadata(), sort_keys=False, allow_unicode=True, width=100),
        ROOT / 'checks' / 'targets.json': json.dumps(TARGETS, indent=2, ensure_ascii=False) + '\n',
        ROOT / 'lean' / 'scripts' / 'Audit.lean': audit,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, f'Source drift: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print(f'{len(TARGETS)} exact targets: ' + ('checked' if args.check else 'generated'))


if __name__ == '__main__':
    main()
