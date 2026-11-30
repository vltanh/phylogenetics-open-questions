#!/usr/bin/env python3
"""Build independent targets, source audits, metadata and reproducible archive.

Never compiles Lean. PyYAML is needed; jsonschema is needed with --schema.
Only canonical definitions and four complete record-support lemmas are copied
into Challenge. All its proof holes are registered comparator targets.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile
import yaml

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / 'lean/ReticulateDP'
PAL = ROOT / 'lean/palomar/ReticulateDP'
FILES = ['Elimination.lean', 'Host.lean', 'Semantics.lean', 'ScopeBounds.lean',
         'Bounds.lean', 'Schedule.lean', 'Pruning.lean']
HELPERS = {'mem_unionScope', 'scope_subset_union', 'total_supported', 'message_supported'}
TARGETS = {
    'distance_spec': ('Host.lean', 'H u v h', 'Lemma 1: shortest host walk'),
    'switch_loss_spec': ('Host.lean', 'H t f h', 'Lemma 1: minimum landing loss'),
    'endpoint_losses': ('Host.lean', 'H e f', 'Section 2.1: endpoint loss formula'),
    'interior_same_losses': ('Host.lean', 'H e t h', 'Section 2.1: zero within-edge loss'),
    'fork_degree_bound': ('Semantics.lean', 'M v s cs h', 'Section 2.2: fork degree bound'),
    'local_factor_scope': ('Semantics.lean', 'M v', 'Proposition 2: concrete family scope'),
    'source_factorization': ('Semantics.lean', 'M vertices a', 'Proposition 2: exact event factorization'),
    'finite_score_iff_admissible': ('Semantics.lean', 'M vertices a', 'Proposition 2: finite score iff admissible'),
    'guarded_compiler_exact': ('Semantics.lean', 'M vertices covers a', 'Proposition 2: extra domain guards preserve every total'),
    'compiler_pruned_message': ('Pruning.lean', 'M vertices prefix hall x hfresh a', 'Proposition 2: restricted-domain messages are exact'),
    'compiler_pruned_support': ('Pruning.lean', 'M vertices prefix', 'Proposition 2: guards persist through all prefixes'),
    'empty_domain_infeasible': ('Pruning.lean', 'M vertices hall x hnone', 'Proposition 2: empty domain infeasibility'),
    'step_exact': ('Elimination.lean', 'x fs a', 'Theorem 3: single elimination identity'),
    'run_optimum': ('Elimination.lean', 'order fs', 'Theorem 3: arbitrary prefix preserves optimum'),
    'complete_order_exact': ('Elimination.lean', 'order fs covers a', 'Theorem 3: complete order yields exact constant'),
    'run_witness': ('Elimination.lean', 'order fs a', 'Theorem 3: backtracking witness'),
    'source_optimization': ('Semantics.lean', 'M vertices', 'Theorem 3: graph association optimum equals factor optimum'),
    'guarded_solver_exact': ('Semantics.lean', 'M vertices order allVertices covers a', 'Theorem 3: concrete pruned compiler optimum'),
    'optimal_association': ('Semantics.lean', 'M vertices order covers a hfinite', 'Theorem 3: optimal source association witness'),
    'ScopeBounds.controlled_step': ('ScopeBounds.lean', 'hR hc hx hxR hu hn hparent hchild', 'Lemma 4: family-scope invariant preservation'),
    'ScopeBounds.prefix_correct': ('ScopeBounds.lean', 'children R d horder hu hd k hk ss hc', 'Lemma 4: explicit descending schedule induction'),
    'elimination_scope_bridge': ('Bounds.lean', 'x fs', 'Lemma 4: literal numerical/scope elimination correspondence'),
    'nonretic_scope_bridge': ('Bounds.lean', 'R k hk fs', 'Lemma 4: numerical/scope schedule correspondence'),
    'nonretic_unique_parent': ('Bounds.lean', 'children', 'Theorem 5: actual reticulation set implies unique parents outside it'),
    'guarded_compiler_width': ('Bounds.lean', 'M vertices d horder hd', 'Theorem 5: concrete initial compiler and nonreticulation width'),
    'boundary_schedule_bound': ('Schedule.lean', 'R xs fs hx hf', 'Theorem 5: residual reticulation buckets'),
    'full_order_covers': ('Schedule.lean', 'R v', 'Theorem 5: every vertex is scheduled'),
    'full_schedule_width': ('Schedule.lean', 'M vertices d horder hd', 'Theorem 5: every full-order bucket has at most r+d+1 variables'),
    'full_schedule_exact': ('Schedule.lean', 'M vertices allVertices a', 'Theorem 5: constructive schedule computes the source optimum'),
    'state_cardinality': ('Bounds.lean', 'm k', 'Corollary 6: common state universe cardinality'),
    'scope_table_cardinality': ('Bounds.lean', 'm k scope', 'Corollary 6: common-universe table cardinality'),
    'pruned_table_cardinality': ('Bounds.lean', 'M scope', 'Corollary 6: dependent domain table cardinality'),
    'pruned_table_bound': ('Bounds.lean', 'M scope D hD', 'Corollary 6: at most D^scope-card entries'),
    'fixed_time_domain_bound': ('Semantics.lean', 'M v ht', 'Corollary 6: singleton windows have at most |E_H| states'),
}

COMMAND = re.compile(r'^(?:theorem|def|abbrev|structure|inductive|namespace|end|section|noncomputable|variable|attribute|open|import)\b', re.M)
DECL = re.compile(r'^(theorem|def|abbrev|structure|inductive)\s+([\w.]+)', re.M)


def chunks(text):
    starts = list(COMMAND.finditer(text))
    if starts and starts[0].start():
        yield text[:starts[0].start()]
    for i, start in enumerate(starts):
        yield text[start.start():starts[i+1].start() if i+1 < len(starts) else len(text)]


def declarations(text):
    for chunk in chunks(text):
        match = DECL.match(chunk)
        if match:
            yield match.group(1), match.group(2), chunk


def header(block):
    return re.split(r'\s:=\s', block, maxsplit=1)[0].rstrip()


def canonical_definitions(text):
    output = []
    for block in chunks(text):
        if block.startswith('import '):
            continue
        match = DECL.match(block)
        if match and match.group(1) == 'theorem' and match.group(2) not in HELPERS:
            continue
        output.append(block)
    return ''.join(output)


def code_only(text):
    return re.sub(r'--[^\n]*', '', re.sub(r'/-[\s\S]*?-/', '', text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--schema', type=Path)
    args = parser.parse_args()
    texts = {f: (LIB / f).read_text() for f in FILES}
    headers = {}
    for name, (file, _, _) in TARGETS.items():
        bare = name.split('.')[-1]
        blocks = {n: b for kind, n, b in declarations(texts[file]) if kind == 'theorem'}
        headers[name] = header(blocks[bare])
    prologue = ('\nnamespace ReticulateDPChallenge\nopen ReticulateDP ReticulateDP.ScopeBounds\n'
                'open scoped BigOperators\nnoncomputable section\n'
                'attribute [local instance] Classical.propDecidable\n'
                'variable {V S : Type*} [DecidableEq V] {n : ℕ}\n\n')
    challenge = 'import Mathlib\n\n' + '\n'.join(canonical_definitions(texts[f]) for f in FILES) + prologue
    solution = 'import ReticulateDP.Main\n' + prologue
    for name, (_, call, _) in TARGETS.items():
        challenge += headers[name] + ' := by\n  sorry\n\n'
        solution += headers[name] + ' := by\n  exact ReticulateDP.' + name + ' ' + call + '\n\n'
    challenge += 'end\nend ReticulateDPChallenge\n'
    solution += 'end\nend ReticulateDPChallenge\n'
    PAL.mkdir(parents=True, exist_ok=True)
    (PAL / 'Challenge.lean').write_text(challenge)
    (PAL / 'Solution.lean').write_text(solution)
    targets = ['ReticulateDPChallenge.' + name.split('.')[-1] for name in TARGETS]
    comparator = {'challenge_module': 'ReticulateDP.Challenge', 'solution_module': 'ReticulateDP.Solution',
                  'theorem_names': targets, 'definition_names': [],
                  'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'], 'enable_nanoda': True}
    (PAL / 'comparator.json').write_text(json.dumps(comparator, indent=2) + '\n')
    audit = 'import ReticulateDP.Main\n\n' + '\n'.join('#print axioms ReticulateDP.' + name for name in TARGETS) + '\n'
    (ROOT / 'lean/scripts/Audit.lean').write_text(audit)
    metadata = {
      'version': 'v0.4',
      'project': {'name': 'Exact per-order scoring for reticulate cophylogeny',
        'description': 'Concrete source-model event factors, exact elimination with association witnesses, safe domain pruning, and an explicit parasite-reticulation scope bound. Complete source-reviewed Lean draft; uncompiled.',
        'authors': ['The-Anh Vu-Le'], 'license': 'Apache-2.0', 'responsible_maintainers': ['The-Anh Vu-Le']},
      'classification': {'arxiv': ['cs.DM', 'q-bio.PE'], 'msc2020': ['05C85', '68Q25', '92D15']},
      'sources': [
        {'title': 'Exact per-order scoring for reticulate cophylogeny', 'authors': ['The-Anh Vu-Le'],
         'type': 'original-proof', 'location': 'docs/paper.pdf', 'relationship': 'other',
         'note': 'Accompanying AI-assisted research draft; not peer reviewed.'},
        {'title': 'On the Computational Complexity of the Reticulate Cophylogeny Reconstruction Problem',
         'authors': ['Ran Libeskind-Hadas', 'Michael A. Charleston'], 'id': 'doi:10.1089/cmb.2008.0084',
         'type': 'article', 'location': 'Journal of Computational Biology 16(1), 105-117 (2009)',
         'relationship': 'background', 'note': 'Source local event model, shortest-distance scoring, and Section 5 reticulate-parasite heuristic question.', 'author_endorsement': 'not-contacted'},
        {'title': 'Bucket elimination: A unifying framework for reasoning', 'authors': ['Rina Dechter'],
         'id': 'doi:10.1016/S0004-3702(99)00059-4', 'type': 'article',
         'location': 'Artificial Intelligence 113(1-2), 41-85 (1999)', 'relationship': 'background',
         'note': 'Established variable-elimination framework; not claimed as a new invention.', 'author_endorsement': 'not-contacted'}],
      'related_formalizations': [],
      'status': {'scope': 'All new mathematical paper claims: concrete host walk distances and landing minima, event-count/factor semantics, optimal associations, arbitrary elimination, exact domain pruning, explicit full schedule with r+d+1 scope bound, and finite table cardinalities. Operational machine-time semantics is not formalized. No compilation or kernel verification. The listed axioms are the permitted standard set; the actual kernel axiom audit has not been run. No custom axiom declarations occur in the source.',
                 'sorry_count': 0, 'sorry_in_definitions': 0,
                 'axioms': ['propext', 'Quot.sound', 'Classical.choice']},
      'automation': {'methods': [{'method': 'agent', 'models': ['OpenAI ChatGPT (exact runtime version not logged)'],
        'framework': 'OpenAI Codex', 'tool_setup': 'Parallel agent research, independent mathematical/source review, executable reference checks, PDF rendering and inspection; no Lean compiler invoked.',
        'cost': {'wall_time': 'not tracked', 'spend_usd': 'not tracked', 'hardware': 'local container'},
        'prompting_notes': 'Prioritize untouched longstanding multiple-input-tree network questions; produce one matching paper, Lean draft and Palomar package per question, without compilation.'}],
        'spend_usd': 'not tracked', 'notes': 'AI-assisted complete proof source. No human expert review, kernel replay, comparator execution or NanoDa execution claimed.'},
      'fidelity': {'divergences': 'The model exposes degree-compatible and divergence-only endpoint policies for one-child parasite events. It reproduces the source shortest-distance scoring with separately certified distinct-first-arc admissibility, without asserting a jointly shortest routing. All new mathematical claims are aligned; the runtime is the standard operational interpretation of proved scope/cardinality bounds.'},
      'review': {'status': 'self-assessed', 'reviewers': ['none'],
                 'notes': 'Independent collaborating-agent source review and exact computational regression checks completed. External review and kernel compilation remain.'},
      'alignment': {'namespace': 'ReticulateDPChallenge', 'statements': [
        {'source': claim, 'lean': 'ReticulateDPChallenge.' + name.split('.')[-1],
         'module': 'ReticulateDP.Solution', 'status': 'proved',
         'note': 'Complete source proof draft; not compiled or kernel checked.'}
        for name, (_, _, claim) in TARGETS.items()]},
      'acknowledgements': 'Lean 4, Mathlib, and the source authors. Original authors have not endorsed the draft.'}
    (PAL / 'formalization.yaml').write_text(yaml.safe_dump(metadata, sort_keys=False, allow_unicode=True))
    for file, text in texts.items():
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', code_only(text)), file
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', code_only(solution))
    assert len(re.findall(r'\bsorry\b', code_only(challenge))) == len(TARGETS)
    assert 'import ReticulateDP.' not in challenge
    for text in texts.values():
        for kind, _, block in declarations(text):
            if kind != 'theorem':
                assert block in challenge
    for name in TARGETS:
        assert headers[name] in challenge and headers[name] in solution
    schema_valid = False
    if args.schema:
        import jsonschema
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        schema_valid = True
    report = {'registered_targets': len(TARGETS), 'challenge_holes': len(TARGETS),
      'unregistered_challenge_holes': 0, 'canonical_support_lemmas': sorted(HELPERS),
      'canonical_definitions_identical': True, 'statement_headers_identical': True,
      'library_admissions': 0, 'solution_admissions': 0,
      'schema_version': 'v0.4', 'schema_validated': schema_valid,
      'lean_compilation': 'not run', 'kernel_check': 'not run',
      'kernel_axiom_audit': 'not run',
      'comparator_execution': 'not run', 'nanoda_execution': 'not run',
      'pdf': 'compiled from included TeX; all pages visually inspected',
      'archive_byte_verification': 'performed by this script after creation'}
    (ROOT / 'checks/static-report.json').write_text(json.dumps(report, indent=2) + '\n')
    excluded = {'.aux', '.log', '.out', '.toc', '.png', '.zip', '.pyc'}
    paths = sorted(p for p in ROOT.rglob('*') if p.is_file() and p.suffix not in excluded
                   and p.name != 'MANIFEST.sha256' and '.lake' not in p.parts and '__pycache__' not in p.parts)
    (ROOT / 'MANIFEST.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' + str(p.relative_to(ROOT)) + '\n' for p in paths))
    paths.append(ROOT / 'MANIFEST.sha256')
    with zipfile.ZipFile(ROOT / 'submission.zip', 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in sorted(paths):
            info = zipfile.ZipInfo(str(path.relative_to(ROOT)), (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes())
    with zipfile.ZipFile(ROOT / 'submission.zip') as archive:
        for path in paths:
            assert archive.read(str(path.relative_to(ROOT))) == path.read_bytes()
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
