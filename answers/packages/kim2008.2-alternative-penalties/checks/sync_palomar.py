"""Generate Comparator statements and the axiom audit from the proved interfaces."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / 'lean'
namespace = 'AlternativePenalties'
modules = ('Entropy', 'Profiles', 'Moments', 'Mixture', 'Quantization')
export = {
    'homogeneous_raw_entropy_differs', 'entropy_center_identity', 'centered_entropy_zero',
    'hard_marginal_disagreement', 'marginal_entropy_gap', 'olsen_profile',
    'olsen_zero_iff_proportional', 'enough_moments', 'too_few_moments',
    'marginal_mixture_optimizer', 'conditional_gradient_certificate', 'quantized_rate_law_bound',
}
signatures = []
for module in modules:
    source = (lean / namespace / f'{module}.lean').read_text()
    signatures.extend(sig for sig in re.findall(r'^theorem ([\s\S]+?) := by\n', source, re.MULTILINE)
                      if sig.split()[0] in export)
names = [sig.split()[0] for sig in signatures]
assert set(names) == export
palomar = lean / 'palomar' / namespace
header = (f'import {namespace}.Defs\n\nopen scoped BigOperators\n'
          f'open MeasureTheory\n\nnamespace {namespace}\n\n')
stubs = '\n\n'.join(f'theorem {sig} := by\n  sorry' for sig in signatures)
(palomar / 'Challenge.lean').write_text(header + stubs + f'\n\nend {namespace}\n')
(palomar / 'Solution.lean').write_text(f'import {namespace}\n')
config = dict(challenge_module=f'{namespace}.Challenge', solution_module=f'{namespace}.Solution',
              theorem_names=[f'{namespace}.{name}' for name in names], definition_names=[],
              enable_nanoda=True, permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
(palomar / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
audit = lean / 'scripts' / 'Audit.lean'
audit.parent.mkdir(exist_ok=True)
audit.write_text(f'import {namespace}.Solution\n\n' + ''.join(f'#print axioms {name}\n' for name in config['theorem_names']))
