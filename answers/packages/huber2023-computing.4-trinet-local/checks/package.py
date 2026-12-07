"""Generate or check the registered theorem wrappers and axiom audit."""
import argparse
import json
import re
from pathlib import Path


targets = {
    'unanimous_local': 'ha ht hn unique',
    'input_admissible': 'h ha least fixStars',
    'optimal_exists': 'h fixStars',
    'optimal_extras_le_disputed': 'h starStatus hn',
    'resolvedCount_eq_extras_add_locks': 'preserves',
    'minimum_tree_of_feasible_equivalence': 'feasible',
    'finite_tables_of_encoding': 'encode agrees determines',
}
lean = Path(__file__).resolve().parents[1] / 'lean'
palomar = lean / 'palomar/TrinetLocal'
namespace = 'TrinetLocalChallenge'
results = (lean / 'TrinetLocal/Results.lean').read_text()
files = {}
for module, imported in [('Challenge', 'Defs'), ('Solution', 'Results')]:
    lines = ['module', f'public import TrinetLocal.{imported}', '', 'public section', '',
             f'namespace {namespace}', '', 'open TrinetLocal']
    for name in targets:
        statement = re.search(rf'^theorem {name}\b.*?(?= := by| :=\n)', results,
                              flags=re.MULTILINE | re.DOTALL).group()
        proof = 'by\n  sorry' if module == 'Challenge' else f'\n  TrinetLocal.{name} {targets[name]}'
        lines.extend(['', f'{statement} :='+(' ' if module == 'Challenge' else '') + proof])
    lines.extend(['', f'end {namespace}', ''])
    files[palomar / f'{module}.lean'] = '\n'.join(lines)

config = dict(
    challenge_module='TrinetLocal.Challenge',
    solution_module='TrinetLocal.Solution',
    theorem_names=[f'{namespace}.{name}' for name in targets],
    definition_names=[],
    permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
)
files[palomar / 'comparator.json'] = json.dumps(config, indent=2) + '\n'
files[lean / 'scripts/Audit.lean'] = ('import TrinetLocal.Solution\n\n' + ''.join(
    f'#print axioms TrinetLocal.{name}\n#print axioms {namespace}.{name}\n' for name in targets))

parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
for path, value in files.items():
    if args.check:
        assert path.read_text() == value, path
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(value)
print('Registered statements, Comparator and axiom audit agree.')
