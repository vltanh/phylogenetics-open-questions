"""Generate scoped Challenge statements, Comparator targets and the axiom audit."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / 'lean'
th = 'LossSpecies'
modules = ('Decomposition', 'CapacityProof', 'Main')
export = {
    'local_map_iff', 'localDecomposition', 'totalDecomposition',
    'restrict_capacity_history', 'normalize_capacity_history', 'capacity_star_history',
    'literal_history_minimum', 'independent_child_minima', 'partition_choice_minimum',
    'minimizing_children_iff', 'partition_tie_product', 'complete_origin_penalty', 'complete_star_aggregate',
}
signatures = []
for module in modules:
    source = (lean / th / f'{module}.lean').read_text()
    signatures.extend(sig for sig in re.findall(r'^theorem ([\s\S]+?) := by\n', source, re.MULTILINE)
                      if sig.split()[0] in export)
names = [sig.split()[0] for sig in signatures]
assert set(names) == export
palomar = lean / 'palomar' / th
header = f'import {th}.Defs\n\nset_option autoImplicit false\n\nopen scoped BigOperators\n\nnamespace {th}\n\nopen Finset\n\n'
stubs = '\n\n'.join(f'theorem {sig} := by\n  sorry' for sig in signatures)
(palomar / 'Challenge.lean').write_text(header + stubs + f'\n\nend {th}\n')
(palomar / 'Solution.lean').write_text(f'import {th}.Main\n')
config = dict(challenge_module=f'{th}.Challenge', solution_module=f'{th}.Solution',
              theorem_names=[f'{th}.{name}' for name in names], definition_names=[],
              enable_nanoda=True, permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
(palomar / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
audit = lean / 'scripts' / 'Audit.lean'
audit.parent.mkdir(exist_ok=True)
audit.write_text(f'import {th}.Solution\n\n' + ''.join(f'#print axioms {name}\n' for name in config['theorem_names']))
