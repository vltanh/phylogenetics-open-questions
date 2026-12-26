"""Generate or check the registered theorem wrappers and the kernel audit."""
import argparse
import json
from pathlib import Path


targets = {
    'rootAut_isPGroup': 'M reach degree',
    'binary_symmetries_necessary': 'M binary H lifts',
    'three_taxon_obstruction': 'M binary',
    'odd_part_divides_orbits': 'B',
    'least_orbit_of_sylow_display': 'B P M binary lifts',
}
lean = Path(__file__).resolve().parents[1] / 'lean'
palomar = lean / 'palomar/CanonicalBinet'
results = (lean / 'CanonicalBinet/Results.lean').read_text()
namespace = 'CanonicalBinetChallenge'
files = {}
for module, imported in (('Challenge', 'Defs'), ('Solution', 'Results')):
    lines = [
        'module', '', f'public import CanonicalBinet.{imported}', '', 'public section', '',
        f'namespace {namespace}', '', 'open CanonicalBinet',
    ]
    for name, arguments in targets.items():
        start = results.index(f'theorem {name} ')
        statement = results[start:results.index(' := by\n', start)]
        body = ' := by\n  sorry' if module == 'Challenge' else f' :=\n  CanonicalBinet.{name} {arguments}'
        lines.extend(['', statement + body])
    lines.extend(['', f'end {namespace}', ''])
    files[palomar / f'{module}.lean'] = '\n'.join(lines)
config = dict(
    challenge_module='CanonicalBinet.Challenge',
    solution_module='CanonicalBinet.Solution',
    theorem_names=[f'{namespace}.{name}' for name in targets],
    definition_names=[],
    permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
)
files[palomar / 'comparator.json'] = json.dumps(config, indent=2) + '\n'
files[lean / 'scripts/Audit.lean'] = ('import CanonicalBinet.Solution\n\n' + ''.join(
    f'#print axioms CanonicalBinet.{name}\n#print axioms {namespace}.{name}\n' for name in targets))

parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
for path, value in files.items():
    if args.check:
        assert path.read_text() == value, path
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(value)
print('Challenge, Solution, Comparator and audit targets agree.')
