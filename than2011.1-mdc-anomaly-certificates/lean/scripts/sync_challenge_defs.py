from pathlib import Path
root = Path(__file__).resolve().parents[1]
challenge = root / 'palomar/MDCAnomaly/Challenge.lean'
s = challenge.read_text()
a, tail = s.split('-- BEGIN SHARED DEFINITIONS\n', 1)
old, b = tail.split('-- END SHARED DEFINITIONS\n', 1)
expected = (root / 'MDCAnomaly/Defs.lean').read_text()
assert old == expected, 'Challenge definitions differ from the implementation'
print('Challenge definitions match byte for byte.')
