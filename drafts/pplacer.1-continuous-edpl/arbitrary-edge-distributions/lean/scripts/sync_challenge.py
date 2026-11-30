#!/usr/bin/env python3
"""Generate/check independent definitions and literal theorem signatures.

This checks source alignment, not elaboration or Lean kernel validity.
"""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / 'palomar/EdgeSpread'
SPECS = [
    ('Interval', 'chord_bound', 'L x y hx hy'),
    ('Interval', 'mean_mem_interval', 'μ L hμ'),
    ('Interval', 'gini_nonnegative', 'μ'),
    ('Interval', 'gini_upper', 'μ L hL hμ'),
    ('Interval', 'endpointLaw_probability', 'L q hq'),
    ('Interval', 'endpointLaw_support', 'L q hL'),
    ('Interval', 'endpoint_exact', 'L q hL hq'),
    ('Interval', 'dirac_exact', 'm'),
    ('Interval', 'upper_attainment', 'L m hL hm'),
    ('Main', 'spread_decomposition', 'c a μ p hμ'),
    ('Main', 'spread_bounds', 'c a μ p L hL hs'),
    ('Main', 'mean_replacement_attains', 'c a μ p'),
    ('Main', 'endpoint_replacement_attains', 'c a μ p L hL hs'),
    ('Main', 'spread_mesh_bound', 'c a μ p L h hp hpsum hL hs'),
    ('Representatives', 'representative_error', 'c a μ p r hp hpsum ha'),
]
BEGIN, END = '-- BEGIN SHARED DEFINITIONS\n', '-- END SHARED DEFINITIONS\n'


def shared(text):
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        raise AssertionError('Expected exactly one shared-definition block')
    return text[text.index(BEGIN):text.index(END)+len(END)]


def header(text, name):
    # The first assignment starts the proof, whether term-style or tactic-style.
    # Our exported signatures contain no local `let` or default-value binder.
    pat = r'\b(?:lemma|theorem)\s+' + re.escape(name) + r'\b[\s\S]*?(?=\s*:=)'
    m = re.search(pat, text)
    if not m:
        raise AssertionError(f'Missing theorem signature: {name}')
    if len(re.findall(r'\b(?:lemma|theorem)\s+\w+', m[0])) != 1:
        raise AssertionError(f'Signature swallowed another declaration: {name}')
    return re.sub(r'^lemma\b', 'theorem', m[0].rstrip())


def theorem_names(text):
    return re.findall(r'\b(?:lemma|theorem)\s+(\w+)\b', strip_comments(text))


def strip_comments(text):
    # Lean block comments may nest. Strings are not used in proof modules.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise AssertionError('Unclosed Lean comment')
    return ''.join(out)


def expected():
    defs = (ROOT / 'EdgeSpread/Defs.lean').read_text()
    block = shared(defs)
    imports = defs[:defs.index(BEGIN)]
    prelude = '\nnamespace EdgeSpreadChallenge\n\nopen EdgeSpread\nopen scoped BigOperators\nopen MeasureTheory\nvariable {E : Type*} [Fintype E] [DecidableEq E]\n\n'
    challenge = imports+block+prelude
    solution = 'import EdgeSpread.Representatives\n'+prelude
    for module, name, args in SPECS:
        h = header((ROOT / f'EdgeSpread/{module}.lean').read_text(), name)
        challenge += h+' := by\n  sorry\n\n'
        solution += h+f' := by\n  exact EdgeSpread.{name} {args}\n\n'
    end = 'end EdgeSpreadChallenge\n'
    return challenge+end, solution+end


def check():
    # Regression for term-style proofs: do not consume the following declaration.
    sample = 'theorem first : True := True.intro\ntheorem second : True := by trivial\n'
    assert header(sample, 'first') == 'theorem first : True'
    assert header(sample, 'second') == 'theorem second : True'
    defs = (ROOT / 'EdgeSpread/Defs.lean').read_text()
    challenge = (TARGET / 'Challenge.lean').read_text()
    solution = (TARGET / 'Solution.lean').read_text()
    expected_names = [name for _, name, _ in SPECS]
    for label, text in [('Challenge', challenge), ('Solution', solution)]:
        names = theorem_names(text)
        assert len(names) == len(set(names)), f'{label}: duplicate theorem declarations'
        assert names == expected_names, f'{label}: unexpected declaration count or order'
    assert shared(defs) == shared(challenge), 'Challenge definitions differ'
    for module, name, _ in SPECS:
        h = header((ROOT / f'EdgeSpread/{module}.lean').read_text(), name)
        assert h == header(challenge, name) == header(solution, name), name
    files = list((ROOT/'EdgeSpread').glob('*.lean'))+[TARGET/'Solution.lean']
    for path in files:
        source = strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom)\b', source), path
    config = json.loads((TARGET/'comparator.json').read_text())
    assert config['theorem_names'] == [f'EdgeSpreadChallenge.{name}' for _, name, _ in SPECS]
    print(f'PASS: shared definitions, {len(SPECS)} unique literal theorem signatures, and proof-hole scan.')
    print('Lean elaboration, kernel checking, and Comparator execution have NOT been run.')


if __name__ == '__main__':
    if sys.argv[1:] == ['--check']:
        check()
    elif not sys.argv[1:]:
        challenge, solution = expected()
        TARGET.mkdir(parents=True, exist_ok=True)
        (TARGET/'Challenge.lean').write_text(challenge)
        (TARGET/'Solution.lean').write_text(solution)
        config = {
            'challenge_module': 'EdgeSpread.Challenge',
            'solution_module': 'EdgeSpread.Solution',
            'theorem_names': [f'EdgeSpreadChallenge.{name}' for _, name, _ in SPECS],
            'definition_names': [],
            'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
            'enable_nanoda': True,
        }
        (TARGET/'comparator.json').write_text(json.dumps(config, indent=2)+'\n')
        audit = 'import Lean.Elab.Command\nimport EdgeSpread.Representatives\nimport EdgeSpread.Solution\n\n'
        audit += 'open Lean Elab Command\n\nnamespace EdgeSpreadAudit\n\n'
        audit += 'def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n\n'
        names = [f'``{ns}.{name}' for ns in ('EdgeSpread', 'EdgeSpreadChallenge') for _, name, _ in SPECS]
        audit += 'def targets : List Name :=\n  ['+',\n   '.join(names)+']\n\n'
        audit += '''elab "#audit_edge_spread" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all (allowed.contains ·) do
      throwError m!"Nonstandard axiom dependency in {n}: {axs}"
    checked := checked.insert n
    logInfo m!"{n}: {axs}"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`EdgeSpread).isPrefixOf m && m != `EdgeSpread.Challenge then
      for n in d.constNames do
        if checked.contains n then continue
        let axs ← liftCoreM <| collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError m!"Nonstandard axiom dependency in {n}: {axs}"
        checked := checked.insert n
  logInfo m!"Passed enforced axiom audit for {checked.size} library/Solution declarations."

end EdgeSpreadAudit

#audit_edge_spread
'''
        (ROOT/'scripts/Audit.lean').write_text(audit)
        check()
    else:
        raise SystemExit('Usage: sync_challenge.py [--check]')
