"""Check the selected question's source package, excluding local build caches."""
import json
from pathlib import Path
import sys
import tomllib

root = Path(sys.argv[1]).resolve()
lean = root / 'lean'
tomllib.loads((lean / 'lakefile.toml').read_text())
json.loads((lean / 'lake-manifest.json').read_text())
sources = [p for p in lean.rglob('*.lean') if '.lake' not in p.parts]
assert sources, 'No Lean sources'
for source in sources:
    assert not source.is_symlink(), source
    text = source.read_text()
    assert text.splitlines()[0].strip() == 'module', source
    assert len(text.splitlines()) <= 10000, source
configs = list((lean / 'palomar').glob('*/comparator.json'))
assert len(configs) == 1, configs
config = json.loads(configs[0].read_text())
assert set(config) <= {'challenge_module', 'solution_module', 'theorem_names',
                       'definition_names', 'permitted_axioms', 'enable_nanoda'}
assert config['theorem_names']
assert set(config['permitted_axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
challenge = configs[0].parent / 'Challenge.lean'
assert challenge.stat().st_size <= 100 * 1024
assert len(challenge.read_text().splitlines()) <= 1000
assert (configs[0].parent / 'formalization.yaml').is_file()
print(f'PASS: {len(sources)} module headers; source and Challenge size limits; package structure')
