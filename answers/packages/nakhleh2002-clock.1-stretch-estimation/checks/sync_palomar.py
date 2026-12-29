"""Generate Comparator statements and the axiom audit from the proved interfaces."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / 'lean'
module_name = 'ClockStretch'
namespace = 'ClockStretchSolution'
modules = ('Stability', 'Grid', 'Star')
export = {
    'stretch_stability', 'signal_to_log_budget', 'preserve_grid_moments_locally',
    'jc_star_matching_law', 'bounded_rate_log_stretch',
}
signatures = []
for module in modules:
    source = (lean / module_name / f'{module}.lean').read_text()
    signatures.extend(sig for sig in re.findall(r'^theorem ([\s\S]+?) := by\n', source, re.MULTILINE)
                      if sig.split()[0] in export)
names = [sig.split()[0] for sig in signatures]
assert set(names) == export
palomar = lean / 'palomar' / module_name
header = (f'import {module_name}.Defs\n\nopen Filter {module_name}\n'
          f'open scoped BigOperators\n\nnamespace {namespace}\n\n')
stubs = '\n\n'.join(f'theorem {sig} := by\n  sorry' for sig in signatures)
(palomar / 'Challenge.lean').write_text(header + stubs + f'\n\nend {namespace}\n')
(palomar / 'Solution.lean').write_text(f'import {module_name}.Main\n')
config = dict(challenge_module=f'{module_name}.Challenge', solution_module=f'{module_name}.Solution',
              theorem_names=[f'{namespace}.{name}' for name in names], definition_names=[],
              enable_nanoda=True, permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
(palomar / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
audit = lean / 'scripts' / 'Audit.lean'
audit.parent.mkdir(exist_ok=True)
audit.write_text(f'import {module_name}.Solution\n\n' + ''.join(f'#print axioms {name}\n' for name in config['theorem_names']))
