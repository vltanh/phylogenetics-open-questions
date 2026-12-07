"""Generate Comparator statements and the axiom audit from the proved interfaces."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / 'lean'
namespace = 'NegativeComplexity'
modules = ('Main', 'Entropy', 'Information', 'Witness')
export = {
    'binary_normalizations', 'log_interval', 'color_invariant_complexity',
    'binary_entropy_contraction', 'information_one_step', 'strict_nonreconstruction',
    'explicit_negative', 'witness_strictly_subcritical', 'binary_counterexample',
}
signatures = []
for module in modules:
    source = (lean / namespace / f'{module}.lean').read_text()
    signatures.extend(sig for sig in re.findall(r'^theorem ([\s\S]+?) := by\n', source, re.MULTILINE)
                      if sig.split()[0] in export)
names = [sig.split()[0] for sig in signatures]
assert set(names) == export
palomar = lean / 'palomar' / namespace
header = (f'module\n\npublic import {namespace}.Defs\n\n@[expose] public section\n\n'
          f'open scoped BigOperators\n\nnamespace {namespace}\n\n')
stubs = '\n\n'.join(f'theorem {sig} := by\n  sorry' for sig in signatures)
(palomar / 'Challenge.lean').write_text(header + stubs + f'\n\nend {namespace}\n')
(palomar / 'Solution.lean').write_text(f'module\n\npublic import {namespace}.Witness\n')
config = dict(challenge_module=f'{namespace}.Challenge', solution_module=f'{namespace}.Solution',
              theorem_names=[f'{namespace}.{name}' for name in names], definition_names=[],
              enable_nanoda=True, permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
(palomar / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
audit = lean / 'scripts' / 'Audit.lean'
audit.parent.mkdir(exist_ok=True)
audit.write_text(f'import {namespace}.Solution\n\n' + ''.join(f'#print axioms {name}\n' for name in config['theorem_names']))
