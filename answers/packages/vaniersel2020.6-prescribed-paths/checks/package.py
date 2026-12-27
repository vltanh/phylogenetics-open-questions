"""Generate or check the registered theorem wrappers and the kernel audit."""
import argparse
import json
from pathlib import Path


targets = {
    "admissible_core_structure": ("Core", "hn D hD"),
    "bounded_of_admissible": ("Completion", "hn D hD"),
    "partition_iff": ("Results", "hn D"),
    "bounded_realization": ("Results", "hn D hD"),
}
lean = Path(__file__).resolve().parents[1] / 'lean'
palomar = lean / 'palomar/PathRealization'
namespace = 'PathRealizationChallenge'
files = {}
for module, imported in (('Challenge', 'Defs'), ('Solution', 'Results')):
    lines = [
        'module', '', f'public import PathRealization.{imported}', '', 'public section', '',
        f'namespace {namespace}', '', 'open PathRealization',
    ]
    for name, (implementation, arguments) in targets.items():
        results = (lean / f"PathRealization/{implementation}.lean").read_text()
        start = results.index(f'theorem {name} ')
        statement = results[start:results.index(' :=', start)]
        body = ' := by\n  sorry' if module == 'Challenge' else f' :=\n  PathRealization.{name} {arguments}'
        lines.extend(['', statement + body])
    lines.extend(['', f'end {namespace}', ''])
    files[palomar / f'{module}.lean'] = '\n'.join(lines)
config = dict(
    challenge_module='PathRealization.Challenge',
    solution_module='PathRealization.Solution',
    theorem_names=[f'{namespace}.{name}' for name in targets],
    definition_names=[],
    permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
)
files[palomar / 'comparator.json'] = json.dumps(config, indent=2) + '\n'
files[lean / 'scripts/Audit.lean'] = ('import PathRealization.Solution\n\n' + ''.join(
    f'#print axioms PathRealization.{name}\n#print axioms {namespace}.{name}\n' for name in targets))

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
