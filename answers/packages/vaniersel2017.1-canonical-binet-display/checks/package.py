"""Recreate or check the independent Challenge and matching Solution signatures."""
from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1] / 'lean'
out = root / 'palomar' / 'CanonicalBinet'
defs = (root / 'CanonicalBinet/Defs.lean').read_text()
results = (root / 'CanonicalBinet/Results.lean').read_text()
body = results.split('namespace CanonicalBinet\n', 1)[1]
challenge = defs + '\nnamespace CanonicalBinetChallenge\nopen CanonicalBinet\n' + body.replace(
    'end CanonicalBinet\n', 'end CanonicalBinetChallenge\n')
solution = results.replace('public import CanonicalBinet.Defs', 'public import CanonicalBinet.Results').replace(
    'namespace CanonicalBinet\n', 'namespace CanonicalBinetChallenge\nopen CanonicalBinet\n').replace(
    'end CanonicalBinet\n', 'end CanonicalBinetChallenge\n')
args = ('n hn', 'hn B thin compatible H hH', 'hn B thin compatible')
names = re.findall(r'^theorem (\w+)', results, re.M)
for name, binders in zip(names, args, strict=True):
    solution = solution.replace('  sorry', '  exact CanonicalBinet.' + name + ' ' + binders, 1)
config = {'challenge_module': 'CanonicalBinet.Challenge', 'solution_module': 'CanonicalBinet.Solution',
          'theorem_names': ['CanonicalBinetChallenge.' + name for name in names],
          'definition_names': [], 'permitted_axioms': ['propext','Quot.sound','Classical.choice'],
          'enable_nanoda': True}
files = {'Challenge.lean': challenge, 'Solution.lean': solution,
         'comparator.json': json.dumps(config, indent=2) + '\n'}
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
ns = parser.parse_args()
for name, value in files.items():
    path = out / name
    if ns.check:
        assert path.read_text() == value, name
    else:
        path.write_text(value)
print('Three independent Challenge targets and corresponding Solution signatures synchronized.')
