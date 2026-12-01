"""Static interface checks; this script does not run Lean or certify elaboration."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
defs = (ROOT / 'SharedQuartet/Defs.lean').read_text()
main = (ROOT / 'SharedQuartet/Main.lean').read_text()
challenge = (ROOT / 'palomar/SharedQuartet/Challenge.lean').read_text()
solution = (ROOT / 'palomar/SharedQuartet/Solution.lean').read_text()
targets = json.loads((ROOT / 'targets.json').read_text())
shared = 'namespace SharedQuartet' + defs.split('namespace SharedQuartet', 1)[1]
copied = challenge.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('\n-- END SHARED DEFINITIONS', 1)[0]
assert shared == copied, 'Challenge definitions differ from canonical definitions'
for target in targets:
    name = target['name']
    pattern = r'^theorem ' + name + r'\b[\s\S]*? :='
    headers = [re.search(pattern, text, re.M).group(0) for text in (main, challenge, solution)]
    assert len(set(headers)) == 1, ('signature mismatch', name)
    assert 'exact SharedQuartet.' + name + ' ' + target['arguments'] in solution
assert len(targets) == 19
assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100*1024
assert challenge.count('  sorry') == len(targets)
for path in ROOT.rglob('*.lean'):
    text = path.read_text()
    assert text.splitlines()[0] == 'module', ('missing module header', path)
    if path.name != 'Challenge.lean':
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', text), ('untrusted source item', path)
assert '31ce06eaadf4a200c0e1407c5f10953cf606b8f8' in (ROOT/'lakefile.toml').read_text()
config = json.loads((ROOT/'palomar/SharedQuartet/comparator.json').read_text())
assert config['theorem_names'] == ['SharedQuartetChallenge.' + x['name'] for x in targets]
print(json.dumps({'target_count': len(targets), 'challenge_lines': len(challenge.splitlines()),
                  'canonical_definitions': 'match', 'literal_signatures': 'match',
                  'static_admission_scan': 'pass', 'compiles_in_this_static_check': False,
                  'recorded_verification': json.loads((ROOT.parent/'checks/verification.json').read_text())}, indent=2))
