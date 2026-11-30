from pathlib import Path
import re
p = Path(__file__).resolve().parents[1] / 'lean' / 'palomar' / 'CharacterGrowth'
a, b = [(p / name).read_text() for name in ('Challenge.lean', 'Solution.lean')]
pattern = r'(?ms)^theorem\s+.*?(?= := by)'
assert re.findall(pattern, a) == re.findall(pattern, b), 'statement mismatch'
assert not re.search(r'\b(sorry|admit|axiom)\b', b), 'placeholder found in solution'
print('Textual statements match; not a Lean kernel check.')
