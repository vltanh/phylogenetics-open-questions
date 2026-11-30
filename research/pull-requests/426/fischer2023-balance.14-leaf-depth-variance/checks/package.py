"""Synchronize independent Palomar interfaces and optionally build the archive.

Run without arguments for source/interface/schema validation. Add --archive
after all source, documentation, and PDF files are final. No command here runs
Lean, Lake, Comparator, NanoDa, or an external submission service.
"""
from argparse import ArgumentParser
from pathlib import Path
import hashlib
import json
import re
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
MODULES = [
    'Defs', 'Trees', 'YuleCertificates', 'YuleJets', 'YuleClosed',
    'PdaClosed', 'PdaKernel', 'PdaTrees', 'PdaSupport', 'PdaRecurrences', 'PdaMain',
]
TARGETS = {
    'histories_are_trees': 'k',
    'history_leaf_count': 'k xs h',
    'depthHistories_length': 'k',
    'statistics_splitDepths': 'xs',
    'yule_normalized': 'k',
    'yule_W': 'k',
    'yule_W2': 'k',
    'yule_mean_closed': 'k',
    'yule_variance_closed': 'k',
    'planeTrees_complete': 't',
    'mem_planeTrees_iff': 'n t',
    'planeTrees_nodup': 'n',
    'planeTrees_count': 'n hn',
    'treeS_fork': 'l r',
    'treeQ_fork': 'l r',
    'pdaSum_graft': 'n f',
    'rootPolynomial_expanded': 'j n l r',
    'candidate_recurrence': 'j n',
    'rawMoment_candidate': 'n j',
    'kernel_convolution': 'r s n',
    'euler_kernel': 'r n',
    'pda_kernel_factor': "r n hr hr' hn",
    'pda_actual_mean_closed': 'n hn',
    'pda_actual_variance_closed': 'n hn',
}
DECL = re.compile(
    r'(?m)^(?:@\[[^\n]*?\]\s*)?'
    r'(?:(?:noncomputable|private|protected)\s+)*'
    r'(def|abbrev|inductive|structure|instance|theorem|lemma)\s+'
    r"([A-Za-z_][A-Za-z_0-9'.]*)\b")


def mask_comments(source):
    """Keep offsets/newlines while masking nested Lean comments and strings."""
    output = list(source)
    i = depth = 0
    quoted = False
    while i < len(source):
        if depth:
            if source.startswith('/-', i):
                output[i:i + 2] = '  '
                depth += 1
                i += 2
            elif source.startswith('-/', i):
                output[i:i + 2] = '  '
                depth -= 1
                i += 2
            else:
                if source[i] != '\n':
                    output[i] = ' '
                i += 1
        elif quoted:
            if source[i] == '\\' and i + 1 < len(source):
                output[i:i + 2] = '  '
                i += 2
            else:
                quoted = source[i] != '"'
                if source[i] != '\n':
                    output[i] = ' '
                i += 1
        elif source.startswith('/-', i):
            output[i:i + 2] = '  '
            depth = 1
            i += 2
        elif source.startswith('--', i):
            end = source.find('\n', i)
            end = len(source) if end < 0 else end
            output[i:end] = ' ' * (end - i)
            i = end
        elif source[i] == '"':
            output[i] = ' '
            quoted = True
            i += 1
        else:
            i += 1
    assert depth == 0 and not quoted, 'Unclosed source comment/string'
    return ''.join(output)


def declarations(source):
    masked = mask_comments(source)
    matches = list(DECL.finditer(masked))
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(source)
        close = re.search(r'(?m)^end LeafVariance\s*$', masked[match.start():end])
        if close:
            end = match.start() + close.start()
        tail = masked[match.start():end].rstrip()
        end = match.start() + len(tail)
        yield match.group(1), match.group(2), source[match.start():end] + '\n'


def library_inventory():
    definitions = {}
    theorems = {}
    for module in MODULES:
        source = (LEAN / 'LeafVariance' / (module + '.lean')).read_text()
        for kind, name, body in declarations(source):
            destination = theorems if kind in {'theorem', 'lemma'} else definitions
            assert name not in definitions and name not in theorems, name
            destination[name] = body
    return definitions, theorems


def theorem_header(body):
    assert ':= by' in body, 'Expected a by-style theorem proof'
    header = body.split(':= by', 1)[0].rstrip()
    assert ':=' not in header, 'Unexpected assignment inside theorem header'
    return header


def metadata():
    title = 'The variance of leaf-depth variance under the Yule and uniform models'
    scope = (
        f'{len(TARGETS)} targets identify actual finite tree-model means and variances '
        'with the explicit formulas for every positive leaf count. They include '
        'Yule tree histories, normalization, moments; exhaustive duplicate-free '
        'PDA plane-tree support and its count; root grafting; all nine actual '
        'joint moments; finite coefficient identities. The standard labelled-PDA '
        'to uniform-plane representation follows the paper counting argument; '
        'a separate labelled-tree probability model is not formalized. All Lean '
        'proofs are source-reviewed drafts, deliberately uncompiled.')
    return {
        'version': 'v0.4',
        'project': {
            'name': title,
            'description': 'Claimed complete answer to fischer2023-balance.14. '
                           'Exact all-n variances under both laws, with reproducible '
                           'rational evaluation and an uncompiled Lean proof draft.',
            'authors': ['The-Anh Vu-Le'],
            'license': 'Apache-2.0',
            'responsible_maintainers': ['The-Anh Vu-Le'],
        },
        'classification': {'arxiv': ['math.CO', 'q-bio.PE'],
                           'msc2020': ['05C05', '60C05', '92D15']},
        'sources': [
            {'title': title, 'authors': ['The-Anh Vu-Le'],
             'type': 'original-proof', 'location': 'docs/paper.pdf',
             'relationship': 'formalizes',
             'note': 'This AI-assisted draft. Result Claimed; Lean source-reviewed '
                     'and uncompiled. The paper states the same constructive '
                     'finite models and the explicit representation boundary.'},
            {'title': 'Tree Balance Indices: A Comprehensive Survey',
             'authors': ['Mareike Fischer', 'Lina Herbst', 'Sophie Kersting',
                         'Annemarie Luise Kühn', 'Kristina Wicke'],
             'id': 'doi:10.1007/978-3-031-39800-1', 'type': 'book',
             'location': 'Springer, 2023, Chapter 7, page 74',
             'relationship': 'background', 'author_endorsement': 'not-contacted',
             'note': 'Source of the open question fischer2023-balance.14.'},
            {'title': "On Sackin’s original proposal: the variance of the leaves’ "
                      'depths as a phylogenetic balance index',
             'authors': ['Tomás M. Coronado', 'Arnau Mir', 'Francesc Rosselló',
                         'Lucía Rotger'],
             'id': 'doi:10.1186/s12859-020-3405-1', 'type': 'article',
             'location': 'BMC Bioinformatics 21, 154 (2020)',
             'relationship': 'background', 'author_endorsement': 'not-contacted',
             'note': 'The two means are known results from this source. The '
                     'claimed new results are the variances, not those means.'},
        ],
        'related_formalizations': [],
        'status': {'scope': scope, 'sorry_count': 0,
                   'sorry_in_definitions': 0},
        'automation': {
            'methods': [{'method': 'agent', 'models': ['GPT-6 Astra Pro'],
                         'framework': 'OpenAI Codex',
                         'tool_setup': 'Parallel mathematical research and independent '
                                       'source review; exact shape enumeration and '
                                       'independent literal-table algebra; no Lean compilation.',
                         'cost': {'wall_time': 'not tracked', 'spend_usd': 'not tracked',
                                  'hardware': 'local container'},
                         'prompting_notes': 'Resolve untouched tree-shape questions, '
                                            'strengthen the results, and package matching '
                                            'draft paper and uncompiled Lean proofs.'}],
            'spend_usd': 'not tracked',
            'notes': 'No human proof review, kernel check, executed axiom audit, '
                     'Comparator/NanoDa run, or external Palomar submission is claimed.',
        },
        'fidelity': {'divergences': 'Yule uses leaf-splitting histories with literal '
                                   'tree witnesses. PDA uses an exhaustive duplicate-free '
                                   'list of ordered full binary trees. The known '
                                   'plane-to-labelled shape-weight equality is proved '
                                   'in the paper and credited as the representation '
                                   'bridge; it is not a Lean-labelled model theorem. '
                                   'Arithmetic-operation complexity and Python '
                                   'implementation equivalence are paper/source-level '
                                   'claims, not extracted-code or cost-semantics results.'},
        'review': {'status': 'agent-reviewed',
                   'reviewers': ['Independent AI mathematical and source reviewers'],
                   'notes': 'No Lean compilation or human review. Exact definition '
                            'snapshots and target signatures are checked mechanically; '
                            'this does not establish elaboration or kernel acceptance.'},
        'alignment': {
            'namespace': 'LeafVarianceChallenge',
            'statements': [{'source': name, 'lean': 'LeafVarianceChallenge.' + name,
                            'module': 'LeafVariance.Solution',
                            'status': 'source-reviewed-uncompiled',
                            'note': 'Complete source proof draft; no admissions in '
                                    'the solution or proof library.'}
                           for name in TARGETS],
        },
        'acknowledgements': 'Lean 4, Mathlib, and the authors of the credited '
                            'tree-balance question, means, and probability models.',
    }


def generate():
    definitions, theorems = library_inventory()
    out = LEAN / 'palomar/LeafVariance'
    out.mkdir(parents=True, exist_ok=True)
    challenge = ('import Mathlib\n\n'
                 '-- Independent literal definitions; no proof-library import.\n'
                 'namespace LeafVariance\n\n')
    challenge += '\n'.join(definitions.values())
    challenge += '\nend LeafVariance\n\nnamespace LeafVarianceChallenge\n'
    challenge += 'open LeafVariance Finset\n'
    solution = ('import LeafVariance.Main\n\nnamespace LeafVarianceChallenge\n'
                'open LeafVariance Finset\n')
    for name, arguments in TARGETS.items():
        header = theorem_header(theorems[name])
        challenge += '\n' + header + ' := by\n  sorry\n'
        solution += ('\n' + header + ' := by\n  exact LeafVariance.' + name +
                     (' ' + arguments if arguments else '') + '\n')
    challenge += '\nend LeafVarianceChallenge\n'
    solution += '\nend LeafVarianceChallenge\n'
    (out / 'Challenge.lean').write_text(challenge)
    (out / 'Solution.lean').write_text(solution)
    config = {
        'challenge_module': 'LeafVariance.Challenge',
        'solution_module': 'LeafVariance.Solution',
        'theorem_names': ['LeafVarianceChallenge.' + name for name in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    (out / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
    (out / 'formalization.yaml').write_text(
        yaml.safe_dump(metadata(), sort_keys=False, allow_unicode=True))
    audit = 'import LeafVariance.Main\n'
    audit += '\n'.join('#print axioms LeafVariance.' + name for name in TARGETS) + '\n'
    (LEAN / 'scripts/Audit.lean').write_text(audit)
    return out


def validate(out):
    definitions, theorems = library_inventory()
    challenge = (out / 'Challenge.lean').read_text()
    solution = (out / 'Solution.lean').read_text()
    prefix = challenge.split('namespace LeafVarianceChallenge', 1)[0]
    independent = {name: body for kind, name, body in declarations(prefix)}
    assert independent == definitions, 'Independent definitions differ from source'
    assert 'import LeafVariance.' not in prefix, 'Challenge imports proof library'
    # Every project theorem is forbidden in the definition snapshot, including
    # helper theorems that are not selected comparator targets.
    identifiers = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", mask_comments(prefix)))
    for name in theorems:
        assert name not in identifiers and 'LeafVariance.' + name not in identifiers, (
            'Proof-dependent independent definition: ' + name)
    challenge_targets = {name: body for kind, name, body in declarations(
        challenge.split('namespace LeafVarianceChallenge', 1)[1])}
    solution_targets = {name: body for kind, name, body in declarations(solution)}
    assert set(challenge_targets) == set(solution_targets) == set(TARGETS)
    for name in TARGETS:
        expected = theorem_header(theorems[name])
        assert theorem_header(challenge_targets[name]) == expected, name
        assert theorem_header(solution_targets[name]) == expected, name
    assert len(re.findall(r'\bsorry\b', mask_comments(challenge))) == len(TARGETS)
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')
    files = list((LEAN / 'LeafVariance').glob('*.lean')) + [out / 'Solution.lean']
    for path in files:
        assert not forbidden.search(mask_comments(path.read_text())), path
    config = json.loads((out / 'comparator.json').read_text())
    assert config['definition_names'] == []
    assert config['theorem_names'] == ['LeafVarianceChallenge.' + n for n in TARGETS]
    schema = json.loads((LEAN / 'palomar/formalization.schema.json').read_text())
    jsonschema.validate(yaml.safe_load((out / 'formalization.yaml').read_text()), schema)
    print(f'PASS: {len(TARGETS)} literal matching targets; {len(definitions)} '
          'independent definitions; no proof-library theorem dependencies in '
          'the snapshot; zero solution admissions; official schema valid.')


def archive():
    assert (ROOT / 'docs/paper.pdf').is_file(), 'Final paper PDF is required'
    excluded = {'submission.zip', 'MANIFEST.sha256', 'submission.sha256'}
    files = sorted(path for path in ROOT.rglob('*')
                   if path.is_file() and path.name not in excluded
                   and not {'.git', '.lake', '__pycache__'}.intersection(path.parts)
                   and path.suffix not in {'.aux', '.log', '.out', '.toc', '.pyc'})
    manifest = ''.join(hashlib.sha256(path.read_bytes()).hexdigest() + '  ' +
                       path.relative_to(ROOT).as_posix() + '\n' for path in files)
    (ROOT / 'MANIFEST.sha256').write_text(manifest)
    files.append(ROOT / 'MANIFEST.sha256')
    with zipfile.ZipFile(ROOT / 'submission.zip', 'w',
                         compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive_file:
        for path in sorted(files):
            entry = zipfile.ZipInfo(path.relative_to(ROOT).as_posix(),
                                   date_time=(2026, 11, 29, 0, 0, 0))
            entry.external_attr = 0o644 << 16
            entry.compress_type = zipfile.ZIP_DEFLATED
            archive_file.writestr(entry, path.read_bytes())
    digest = hashlib.sha256((ROOT / 'submission.zip').read_bytes()).hexdigest()
    (ROOT / 'submission.sha256').write_text(digest + '  submission.zip\n')
    with zipfile.ZipFile(ROOT / 'submission.zip') as archive_file:
        assert archive_file.testzip() is None
        assert len(archive_file.namelist()) == len(files)
        for line in manifest.splitlines():
            checksum, name = line.split('  ', 1)
            assert hashlib.sha256(archive_file.read(name)).hexdigest() == checksum, name
    print(f'PASS: deterministic archive, {len(files)} entries, all manifest hashes verified.')
    print('Archive SHA-256:', digest)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    arguments = parser.parse_args()
    directory = generate()
    validate(directory)
    if arguments.archive:
        archive()
