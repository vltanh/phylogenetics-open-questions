"""Generate or check the registered theorem wrappers and the kernel audit."""
import argparse
import json
from pathlib import Path


targets = {
    "eligible_heads_eq": ("Cluster", "hg he"),
    "cluster_at_representative": ("Cluster", "hg hv"),
    "cluster_preservation": ("Cluster", "hg"),
    "terminal_classes_injective": ("Cluster", "hn hg"),
    "splice_lift": ("Rotation", "headPorts tailPorts next prev hn hp"),
    "lift_splice_endpoint": ("Rotation", "w marker has"),
    "project_apex_order": ("Rotation", "hn hg hr"),
}
lean = Path(__file__).resolve().parents[1] / 'lean'
palomar = lean / 'palomar/TerminalCompression'
namespace = 'TerminalCompressionChallenge'
files = {}
for module, imported in (('Challenge', 'Defs'), ('Solution', 'Results')):
    lines = [
        'module', '', f'public import TerminalCompression.{imported}', '', 'public section', '',
        f'namespace {namespace}', '', 'open TerminalCompression',
    ]
    for name, (implementation, arguments) in targets.items():
        results = (lean / f"TerminalCompression/{implementation}.lean").read_text()
        start = results.index(f'theorem {name} ')
        statement = results[start:results.index(' :=', start)]
        body = ' := by\n  sorry' if module == 'Challenge' else f' :=\n  TerminalCompression.{name} {arguments}'
        lines.extend(['', statement + body])
    lines.extend(['', f'end {namespace}', ''])
    files[palomar / f'{module}.lean'] = '\n'.join(lines)
config = dict(
    challenge_module='TerminalCompression.Challenge',
    solution_module='TerminalCompression.Solution',
    theorem_names=[f'{namespace}.{name}' for name in targets],
    definition_names=[],
    permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
)
files[palomar / 'comparator.json'] = json.dumps(config, indent=2) + '\n'
files[lean / 'scripts/Audit.lean'] = ('import TerminalCompression.Solution\n\n' + ''.join(
    f'#print axioms TerminalCompression.{name}\n#print axioms {namespace}.{name}\n' for name in targets))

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
