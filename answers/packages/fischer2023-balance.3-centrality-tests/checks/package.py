"""Generate or check the registered theorem wrappers and the kernel audit."""
import argparse
import json
from pathlib import Path


targets = {
    "vertex_enumeration": ("Main", "t"),
    "exact_closeness_witnesses": ("Main", "a imbalance"),
    "exactClosenessTies": ("Main", ""),
    "realClosenessFails": ("Main", "a"),
    "positiveWeightedClosenessFails": ("Main", "a"),
    "minimumOneFails": ("Main", "coordinates normalized"),
    "positive_eigenvalue_bounds": ("Spectral", "A symmetric x z lam lo hi hx hz eigen lower upper"),
}
lean = Path(__file__).resolve().parents[1] / 'lean'
palomar = lean / 'palomar/Centrality'
namespace = 'CentralityChallenge'
files = {}
for module, imported in (('Challenge', 'Defs'), ('Solution', 'Main')):
    lines = [
        'module', '', f'public import Centrality.{imported}', '', 'public section', '',
        f'namespace {namespace}', '', 'open Centrality', 'open scoped BigOperators',
    ]
    if module == 'Solution':
        lines.insert(3, 'public import Centrality.Spectral')
    for name, (implementation, arguments) in targets.items():
        results = (lean / f"Centrality/{implementation}.lean").read_text()
        start = results.index(f'theorem {name} ')
        statement = results[start:results.index(' :=', start)]
        body = ' := by\n  sorry' if module == 'Challenge' else f' :=\n  Centrality.{name} {arguments}'.rstrip()
        lines.extend(['', statement + body])
    lines.extend(['', f'end {namespace}', ''])
    files[palomar / f'{module}.lean'] = '\n'.join(lines)
config = dict(
    challenge_module='Centrality.Challenge',
    solution_module='Centrality.Solution',
    theorem_names=[f'{namespace}.{name}' for name in targets],
    definition_names=[],
    permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
)
files[palomar / 'comparator.json'] = json.dumps(config, indent=2) + '\n'
files[lean / 'scripts/Audit.lean'] = ('import Centrality.Solution\n\n' + ''.join(
    f'#print axioms Centrality.{name}\n#print axioms {namespace}.{name}\n' for name in targets))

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
