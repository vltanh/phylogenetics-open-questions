"""Check the exact statements and pinned source metadata for the proof package."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / 'lean'
project = lean / 'LossSpecies'
palomar = lean / 'palomar' / 'LossSpecies'
metadata = json.loads((palomar / 'formalization.yaml').read_text())
config = json.loads((palomar / 'comparator.json').read_text())
signature = r'^theorem ([\s\S]+?) := by\n'
exports = [name.removeprefix('LossSpecies.') for name in config['theorem_names']]
challenge = re.findall(signature, (palomar / 'Challenge.lean').read_text(), re.MULTILINE)
assert [sig.split()[0] for sig in challenge] == exports
assert [item['lean'] for item in metadata['alignment']['statements']] == config['theorem_names']
proved = set()
for module in project.glob('*.lean'):
    text = module.read_text()
    assert not re.search(r'\b(sorry|admit)\b|^axiom\s', text, re.MULTILINE)
    proved.update(re.findall(signature, text, re.MULTILINE))
assert set(challenge) <= proved
manifest = json.loads((lean / 'lake-manifest.json').read_text())
pins = {pkg['name']: pkg['rev'] for pkg in manifest['packages']}
assert all(re.fullmatch(r'[a-f0-9]{40}', sha) for sha in pins.values())
assert f'rev = "{pins["mathlib"]}"' in (lean / 'lakefile.toml').read_text()
print('Lean source, Challenge and registry agree.')
