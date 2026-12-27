"""Compare independent definitions, target signatures and permitted axioms."""
import argparse
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser()
parser.add_argument('--check',action='store_true',help='Check the packaged statements.')
parser.parse_args()
if not __debug__:
    raise SystemExit('Run Python with assertions enabled')
root = Path(__file__).resolve().parents[1]/'lean'
out = root/'palomar/ArityThreshold'
defs = (root/'ArityThreshold/Defs.lean').read_text()
solution = (out/'Solution.lean').read_text()
challenge = (out/'Challenge.lean').read_text()
cfg = json.loads((out/'comparator.json').read_text())
assert cfg['challenge_module']=='ArityThreshold.Challenge'
assert cfg['solution_module']=='ArityThreshold.Solution'
assert set(cfg['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
assert set(cfg['external_kernels'])=={'nanoda','con-ron'}
assert challenge.startswith(defs+'\nnamespace ArityThresholdChallenge\n')
assert 'sorry' not in solution and 'ArityThreshold.Challenge' not in solution
pattern = r'^theorem (\w+) (.*?) :='
headers = re.findall(pattern,solution,re.M|re.S)
assert headers and headers==re.findall(pattern,challenge,re.M|re.S)
ids = ['ArityThresholdChallenge.'+name for name,_ in headers]
assert len(set(ids))==len(ids) and ids==cfg['theorem_names']
assert challenge.count('  sorry')==len(ids)
for name,stmt in headers:
    signature = 'theorem '+name+' '+stmt+' :='
    assert any(signature in p.read_text() for p in (root/'ArityThreshold').glob('*.lean')),name
print('Definitions and signatures agree with the independent Challenge.')
