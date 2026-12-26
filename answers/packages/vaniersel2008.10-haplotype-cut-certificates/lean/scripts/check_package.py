#!/usr/bin/env python3
"""Check definition copies and the public Challenge/Solution statements."""
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]

lake = tomllib.loads((ROOT / 'lakefile.toml').read_text())
palomar = next(lib for lib in lake['lean_lib'] if lib['name'] == 'Palomar')
assert set(palomar['roots']) == {
    'HaplotypeCuts.ChallengeDefs', 'HaplotypeCuts.ChallengeGreedy',
    'HaplotypeCuts.Challenge', 'HaplotypeCuts.Solution'}


def definitions(text):
    return text.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split(
        '\n-- END SHARED DEFINITIONS', 1)[0]


def signature(text, name):
    start = text.index('theorem ' + name)
    stop = text.index(':= by', start)
    return ' '.join(text[start:stop].split())


defs = (ROOT / 'HaplotypeCuts/Defs.lean').read_text()
challenge = (ROOT / 'palomar/HaplotypeCuts/Challenge.lean').read_text()
solution = (ROOT / 'palomar/HaplotypeCuts/Solution.lean').read_text()
challenge_defs = (ROOT / 'palomar/HaplotypeCuts/ChallengeDefs.lean').read_text()
challenge_greedy = (ROOT / 'palomar/HaplotypeCuts/ChallengeGreedy.lean').read_text()
assert definitions(defs) == definitions(challenge_defs)
# Separate independent modules preserve Lean's per-module auxiliary-proof cache.
assert 'public import HaplotypeCuts.ChallengeGreedy' in challenge
assert 'public import HaplotypeCuts.ChallengeDefs' in challenge_greedy
for source in [challenge, challenge_defs, challenge_greedy]:
    imports = re.findall(r'^(?:public )?import (\S+)$', source, re.M)
    assert all(not name.startswith('HaplotypeCuts.') or name in {
        'HaplotypeCuts.ChallengeDefs', 'HaplotypeCuts.ChallengeGreedy'} for name in imports)
assert 'HaplotypeCuts.Challenge' not in solution
matching = (ROOT / 'HaplotypeCuts/Matching.lean').read_text()
def matching_definitions(text):
    return text.split('-- BEGIN SHARED MATCHING DEFINITIONS\n', 1)[1].split(
        '\n-- END SHARED MATCHING DEFINITIONS', 1)[0]
assert matching_definitions(matching) == matching_definitions(challenge_defs)
names = ['general_lbsha', 'used_resolution_approximation', 'cut_basis_density',
         'matching_resolution_approximation', 'greedy_correct', 'greedy_resolution_approximation']
greedy = (ROOT / 'HaplotypeCuts/Greedy.lean').read_text()
def greedy_definitions(text):
    return text.split('-- BEGIN SHARED GREEDY DEFINITIONS\n', 1)[1].split(
        '\n-- END SHARED GREEDY DEFINITIONS', 1)[0]
assert greedy_definitions(greedy) == greedy_definitions(challenge_greedy)
for name in names:
    assert signature(challenge, name) == signature(solution, name), name
assert len(re.findall(r'^\s+sorry\s*$', challenge, flags=re.M)) == len(names)
for path in [*(ROOT / 'HaplotypeCuts').glob('*.lean'),
             ROOT / 'palomar/HaplotypeCuts/Solution.lean']:
    source = path.read_text()
    assert not re.search(r'\b(sorry|sorryAx|native_decide)\b', source), path
    assert not re.search(r'^\s*axiom\b', source, re.M), path
audit = (ROOT / 'scripts/Audit.lean').read_text()
expected = {'HaplotypeCuts.' + p.stem for p in (ROOT / 'HaplotypeCuts').glob('*.lean')}
expected.add('HaplotypeCuts.Solution')
assert set(re.findall(r'^import all (\S+)$', audit, re.M)) == expected
assert 'HaplotypeCuts.Challenge' not in re.findall(r'^import all (\S+)$', audit, re.M)
print('Independent definition modules and six signatures match; no library/Solution holes; strict audit covers every module. Comparator checks the full elaborated dependency closure.')
