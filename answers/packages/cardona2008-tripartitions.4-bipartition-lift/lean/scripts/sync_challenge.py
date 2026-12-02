"""Export the independent Palomar challenge from the draft Lean source."""

from pathlib import Path
import re
import sys


root = Path(__file__).resolve().parents[1]
source = root / "BipartitionLift" / "Draft.lean"
challenge = root / "palomar" / "BipartitionLift" / "Challenge.lean"
text = source.read_text()
generated, count = re.subn(
    r" := by\n(?:(?: +[^\n]*)?\n)+?(?=\n(?:/--|structure |abbrev |end ))", " := by\n  sorry\n", text
)
if count != 4:
    raise ValueError(f"Expected four theorem bodies, found {count}")
if "--check" in sys.argv:
    if challenge.read_text() != generated:
        raise SystemExit("Challenge is out of date")
else:
    challenge.write_text(generated)
