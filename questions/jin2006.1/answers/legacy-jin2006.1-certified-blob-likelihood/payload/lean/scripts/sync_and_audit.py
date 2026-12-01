#!/usr/bin/env python3
"""Generate independent Palomar sources; statically check definitions/signatures.

Without --write this is read-only. It does not invoke Lean or a proof kernel.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NAMESPACE = 'BlobLikelihood'
CHALLENGE_NS = 'BlobLikelihoodChallenge'


def body(text):
    return text.split(f'namespace {NAMESPACE}\n', 1)[1].rsplit(f'\nend {NAMESPACE}', 1)[0]


def build():
    definitions = body((ROOT / NAMESPACE / 'Defs.lean').read_text())
    proofs = body((ROOT / NAMESPACE / 'Main.lean').read_text())
    targets = re.findall(r'/- BEGIN TARGET (\w+) -/\n(.*?)/- END TARGET -/',
                         proofs, flags=re.S)
    assert len(targets) == 13 and len(set(name for name, _ in targets)) == 13
    header = 'import Mathlib\n\nnamespace ' + CHALLENGE_NS + '\n'
    footer = '\nend ' + CHALLENGE_NS + '\n'
    challenge = header + definitions + '\n'
    for name, theorem in targets:
        signature = theorem.split(':= by', 1)[0].rstrip()
        assert re.search(r'\btheorem\s+' + name + r'\b', signature)
        challenge += f'\n/- BEGIN TARGET {name} -/\n{signature} := by\n  sorry\n/- END TARGET -/\n'
    challenge += footer
    solution = header + definitions + '\n' + proofs + footer
    return definitions, proofs, targets, challenge, solution


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    definitions, proofs, targets, challenge, solution = build()
    folder = ROOT / 'palomar' / NAMESPACE
    folder.mkdir(parents=True, exist_ok=True)
    files = {'Challenge.lean': challenge, 'Solution.lean': solution}
    config = {
        'challenge_module': NAMESPACE + '.Challenge',
        'solution_module': NAMESPACE + '.Solution',
        'theorem_names': [CHALLENGE_NS + '.' + name for name, _ in targets],
        'definition_names': [CHALLENGE_NS + '.' + name for name in
                             ('K', 'identityChannel', 'inheritance', 'gall', 'weightedGall',
                              'stem', 'mean', 'localUpper', 'amplification', 'Plan',
                              'eval', 'upper', 'comb', 'frontier', 'best', 'finiteMax',
                              'envelope', 'contextScore', 'exactScore', 'relaxedScore')],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import BlobLikelihood.Main\n\n' + '\n'.join(
        '#print axioms ' + NAMESPACE + '.' + name for name, _ in targets) + '\n'
    if args.write:
        for filename, content in files.items():
            (folder / filename).write_text(content)
        (folder / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
        (ROOT / 'scripts' / 'Audit.lean').write_text(audit)
    for filename, content in files.items():
        assert (folder / filename).read_text() == content, f'Stale {filename}: use --write'
    assert json.loads((folder / 'comparator.json').read_text()) == config
    assert (ROOT / 'scripts' / 'Audit.lean').read_text() == audit
    for filename, source in [('Defs', definitions), ('Main', proofs), ('Solution', solution)]:
        # Comments are removed before checking proof commands/declarations.
        clean = re.sub(r'/\-.*?\-/', '', source, flags=re.S)
        clean = re.sub(r'--[^\n]*', '', clean)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', clean), filename
    assert len(re.findall(r'\bsorry\b', challenge)) == len(targets)
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
    assert re.findall(r'^import (.+)$', solution, re.M) == ['Mathlib']
    print(json.dumps({'status': 'passed', 'targets': len(targets),
                      'definition_copies': 'exact', 'target_signatures': 'exact',
                      'solution_proof_replay': 'exact', 'Lean_compiled': False}, indent=2))


if __name__ == '__main__':
    main()
