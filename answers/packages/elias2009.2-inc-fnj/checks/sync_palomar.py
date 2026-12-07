"""Generate the challenge signatures, Comparator targets and axiom audit."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / 'lean'
theory = 'IncFnj'
modules = ('Main', 'Probability')
signatures = []
for module in modules:
    text = (lean / theory / f'{module}.lean').read_text()
    signatures.extend(re.findall(r'^theorem ([\s\S]+?) := by\n', text, re.MULTILINE))
names = [signature.split()[0] for signature in signatures]
directory = lean / 'palomar' / theory
header = (f'import {theory}.Defs\n\nnamespace {theory}\n\n'
          'open MeasureTheory ProbabilityTheory Finset\nopen scoped NNReal\n\n')
challenge = '\n\n'.join(f'theorem {signature} := by\n  sorry' for signature in signatures)
(directory / 'Challenge.lean').write_text(header + challenge + f'\n\nend {theory}\n')
(directory / 'Solution.lean').write_text(''.join(f'import {theory}.{module}\n' for module in modules))
config = {
    'challenge_module': f'{theory}.Challenge',
    'solution_module': f'{theory}.Solution',
    'theorem_names': [f'{theory}.{name}' for name in names],
    'definition_names': [],
    'enable_nanoda': True,
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
}
(directory / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
audit = lean / 'scripts' / 'Audit.lean'
audit.parent.mkdir(exist_ok=True)
lines = [f'import {theory}.Solution', ''] + [f'#print axioms {name}' for name in config['theorem_names']]
audit.write_text('\n'.join(lines) + '\n')
