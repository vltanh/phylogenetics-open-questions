from pathlib import Path
import re
p = Path(__file__).resolve().parents[1] / 'lean' / 'palomar' / 'CharacterGrowth'
a, b = [(p / name).read_text() for name in ('Challenge.lean', 'Solution.lean')]
pattern = r'(?ms)^theorem\s+.*?(?= := by)'
assert re.findall(pattern, a) == re.findall(pattern, b), 'statement mismatch'
definition = r'(?ms)^def UniqueMP\b.*?(?=^theorem)'
challenge_definition = re.findall(definition, a)
solution_definition = re.findall(definition, b)
assert len(challenge_definition) == 1, 'expected one UniqueMP definition'
assert challenge_definition == solution_definition, 'UniqueMP definition mismatch'
assert not re.search(r'\b(sorry|admit|axiom)\b', b), 'placeholder found in solution'
print('Textual statements match; not a Lean kernel check.')
