#!/usr/bin/env python3
"""Regenerate exact Challenge/Solution interfaces and declarative package metadata."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / 'palomar' / 'NonbinaryME'
TARGETS = [
    ('Quartet', 'fitStar_spec', 'v d hv', 'Lemma 1: actual unique star minimizer'),
    ('Quartet', 'fitStar_total', 'v d hv', 'Lemma 1: star total score'),
    ('Binary', 'fitBinary_spec', 'v d hv s', 'Lemma 1: actual unique binary minimizer'),
    ('Binary', 'fitBinary_total', 'v d hv s', 'Lemma 1: binary total score'),
    ('Binary', 'full_quartet_classification', 'v hv b h hh t', 'Theorem 2: all quartet candidates'),
    ('Quartet', 'star_safe_iff', 'v hv', 'Theorem 2: safe-star criterion'),
    ('Threshold', 'ordered_star_safe_iff', 'a b c d ha hb hc hd hab hbc hcd', 'Theorem 3: ordered weights'),
    ('Threshold', 'weight_range_safe', 'a b c d ha hb hc hd hab hbc hcd hbound', 'Theorem 3: universal safe range'),
    ('Threshold', 'family_range_sharp', 'r hr', 'Theorem 3: sharpness of the range'),
    ('Main', 'positive_family', 'r hr b h hh hb', 'Theorem 4: positive family'),
    ('Main', 'arbitrarily_small_multiplier', 'eps heps', 'Theorem 4: vanishing internal-edge multiplier'),
    ('Quartet', 'rational_witness', '', 'Theorem 4: rational positive witness'),
    ('Main', 'positive_grafted_obstruction', 'g w S base r hr h hh hw hm hs hb he', 'Theorem 5: four-block extension'),
    ('Binary', 'witness_score_identity', 'd', 'Theorem 6: exact score contrast'),
    ('Binary', 'witness_score_robust', 'b h eps hh heps hsmall e he', 'Theorem 6: open robustness radius'),
    ('Binary', 'witness_score_boundary', 'b h', 'Theorem 6: sharp boundary'),
    ('Constrained', 'constrained_loss_gap', 's hs y', 'Theorem 7: constrained loss certificate'),
    ('Constrained', 'nonnegative_binary_witness', 's hs', 'Theorem 7: wrong binary NNLS fits'),
]


def signature(module, name):
    text = (ROOT / 'NonbinaryME' / (module + '.lean')).read_text()
    start = re.search(r'^theorem ' + re.escape(name) + r'\b', text, re.M).start()
    return text[start:text.index(':= by', start)].rstrip()


def shared_definitions():
    texts = []
    for file in ('Defs.lean', 'BinaryDefs.lean', 'ConstrainedDefs.lean'):
        text = (ROOT / 'NonbinaryME' / file).read_text()
        texts.append(re.sub(r'^import [^\n]+\n', '', text, flags=re.M).strip())
    return '\n\n'.join(texts)


def metadata():
    branch = 'main'
    source = ('https://github.com/vltanh/phylogenetics-open-questions/tree/' + branch +
              '/drafts/denis2003.2-nonbinary-me-obstruction')
    return {
        'version': 'v0.4',
        'project': {
            'name': 'When unresolved trees defeat object-weighted minimum evolution',
            'description': 'Exact quartet WLS classification, a sharp taxon-weight range, positive counterexamples, finite supported-cut decorations and a nonnegative binary-fit obstruction. Pinned Lean, axiom-audit and Comparator verified original contribution.',
            'authors': ['The-Anh Vu-Le'], 'license': 'Apache-2.0',
            'responsible_maintainers': ['The-Anh Vu-Le']},
        'classification': {'arxiv': ['q-bio.PE', 'math.CO'], 'msc2020': ['92D15', '62F12', '05C05']},
        'sources': [
            {'title': 'When unresolved trees defeat object-weighted minimum evolution',
             'authors': ['The-Anh Vu-Le'], 'type': 'original-proof',
             'location': source, 'relationship': 'other',
             'note': 'Draft docs/paper.tex/PDF accompanying these proof sources; no publication or external submission claimed.'},
            {'title': 'On the consistency of the minimum evolution principle of phylogenetic inference',
             'authors': ['François Denis', 'Olivier Gascuel'],
             'id': 'doi:10.1016/S0166-218X(02)00285-8', 'type': 'article',
             'location': 'Discrete Applied Mathematics 127 (2003), 63–77',
             'relationship': 'background', 'author_endorsement': 'not-contacted',
             'note': 'Original paper read: Section 2 defines binary source and candidate trees and model (3) gives exactly 1/(wi wj) pair variances. Section 5, p. 76, proposes relaxing tree degree. Our positive unresolved-candidate witness refutes the unrestricted extension; all three original length conventions agree on it.'},
            {'title': 'Strengths and limitations of the minimum evolution principle',
             'authors': ['Olivier Gascuel', 'David Bryant', 'François Denis'],
             'id': 'doi:10.1080/106351501753328767', 'type': 'article',
             'location': 'Systematic Biology 50 (2001), 621–627', 'relationship': 'background',
             'author_endorsement': 'not-contacted',
             'note': 'Prior general WLS inconsistency and distinctions among branch-length conventions are credited.'},
            {'title': 'Consistent formulas for estimating the total lengths of trees',
             'authors': ['Stephen J. Willson'], 'id': 'doi:10.1016/j.dam.2005.03.005',
             'type': 'article', 'location': 'Discrete Applied Mathematics 148 (2005), 214–239',
             'relationship': 'background', 'author_endorsement': 'not-contacted',
             'note': 'General theory of consistent linear length formulas; no priority claim for that method.'},
            {'title': 'Combinatorics of least-squares trees',
             'authors': ['Radu Mihaescu', 'Lior Pachter'], 'id': 'doi:10.1073/pnas.0802089105',
             'type': 'article', 'location': 'PNAS 105 (2008), 13206–13211',
             'relationship': 'background', 'author_endorsement': 'not-contacted',
             'note': 'Prior edge-estimator and independence-of-irrelevant-pairs characterization.'}],
        'related_formalizations': [],
        'status': {
            'scope': 'All numbered finite algebraic claims of the draft, using actual finite WLS losses, explicit unique quartet minimizers and supported-cut models for decorations. General tree graph/split representation, asymptotic probability consequences, code refinement and literature priority are not kernel claims. Pinned build, full declaration axiom audit and all 18 Comparator targets passed with NanoDa and Lean default kernels.',
            'sorry_count': 0, 'sorry_in_definitions': 0,
            'axiom_note': 'The enforcing scripts/Audit.lean checks all 227 library and Solution declarations and accepts only propext, Classical.choice and Quot.sound. Comparator separately checks all 18 original target proofs with NanoDa and Lean default kernels.'},
        'automation': {
            'methods': [{'method': 'agent', 'models': ['GPT-6 Astra Pro'],
                'framework': 'OpenAI ChatGPT',
                'tool_setup': 'Parallel question selection, symbolic/rational construction, independent mathematical and source review, actual graph-path checks, pinned Lean build, full declaration audit, independent Challenge/Solution, Comparator and NanoDa kernel checks.',
                'cost': {'wall_time': 'not tracked', 'spend_usd': 'not tracked', 'hardware': 'shared Linux workspace'},
                'prompting_notes': 'Select untouched distance-based gene-tree theoretical questions; strengthen results; one directory per question, draft paper, source-reviewed Lean and Palomar package.'}],
            'spend_usd': 'not tracked',
            'notes': 'The user directed the project; AI agents developed the argument, code and manuscript. No human peer review or source-author endorsement claimed.'},
        'fidelity': {'divergences': 'The numbered paper statements and Challenge use the same finite models and hypotheses. Standard compatible-split/tree-path interpretation and statistical consistency consequences are explicitly outside the finite formal language. This is an original draft contribution, not a formalization of the entire 2003 paper.'},
        'review': {'status': 'agent-reviewed, Lean and NanoDa verified',
                  'reviewers': ['independent research and integration agents'],
                  'notes': 'Exact normal-equation and graph checks, pinned Lean build, 227-declaration axiom audit and all 18 Comparator targets passed with NanoDa and Lean default kernels. All 62 original theorem signatures preserved. Original 2003 paper reviewed. Historical priority provisional.'},
        'alignment': {'namespace': 'NonbinaryMEChallenge',
                      'statements': [{'source': paper, 'lean': 'NonbinaryMEChallenge.' + name,
                                      'module': 'NonbinaryME.Solution',
                                      'status': 'verified',
                                      'note': 'Pinned Lean build and Comparator verified, with NanoDa and Lean default kernels.'}
                                     for module, name, args, paper in TARGETS]},
        'acknowledgements': 'Lean 4, Mathlib and the cited primary authors.'}


def generated_files():
    defs = shared_definitions()
    assert not re.search(r'^(?:theorem|lemma|axiom|constant)\b', defs, re.M), 'Challenge definition modules must contain only definitions'
    assert not re.search(r"^\s*(theorem|lemma|axiom|constant)\b", defs, re.M), "Definition modules must be theorem-free"
    header = '\n\nnamespace NonbinaryMEChallenge\n\nopen NonbinaryME\n\n'
    challenge = 'import NonbinaryME.Defs\nimport NonbinaryME.BinaryDefs\nimport NonbinaryME.ConstrainedDefs\n' + header
    solution = 'import NonbinaryME.Main\n' + header
    for module, name, args, paper in TARGETS:
        sig = signature(module, name)
        challenge += '/-- ' + paper + '. Intentional specification hole. -/\n' + sig + ' := by\n  sorry\n\n'
        solution += '/-- ' + paper + '. -/\n' + sig + ' := by\n  exact NonbinaryME.' + name + (' ' + args if args else '') + '\n\n'
    challenge += 'end NonbinaryMEChallenge\n'
    solution += 'end NonbinaryMEChallenge\n'
    config = {'challenge_module': 'NonbinaryME.Challenge',
              'solution_module': 'NonbinaryME.Solution',
              'theorem_names': ['NonbinaryMEChallenge.' + x[1] for x in TARGETS],
              'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    # JSON is a strict subset of YAML and is accepted by the official v0.4 schema.
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(config, indent=2) + '\n',
            'formalization.yaml': json.dumps(metadata(), ensure_ascii=False, indent=2) + '\n'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    PAL.mkdir(parents=True, exist_ok=True)
    for name, content in generated_files().items():
        path = PAL / name
        if args.check:
            assert path.read_text() == content, 'Out of date: ' + str(path)
        else:
            path.write_text(content)
    if args.check:
        paths = list((ROOT / 'NonbinaryME').glob('*.lean')) + [PAL / 'Solution.lean']
        for path in paths:
            text = re.sub(r'/\-.*?\-/', '', path.read_text(), flags=re.S)
            text = re.sub(r'--[^\n]*', '', text)
            assert not re.search(r'\b(sorry|admit|axiom)\b', text), path
        assert len(TARGETS) == len({x[1] for x in TARGETS})
        print(f'PASS: {len(TARGETS)} literal interfaces and shared theorem-free definition modules; no proof-source admissions.')
        print('This source-consistency check does not execute Lean; see REVIEW.md for the completed independent build and kernel checks.')


if __name__ == '__main__':
    main()
