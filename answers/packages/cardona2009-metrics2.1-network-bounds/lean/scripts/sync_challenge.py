"""Export the independent Palomar challenge from the draft Lean source."""

from pathlib import Path
import re
import sys


root = Path(__file__).resolve().parents[1]
source = root / "NetworkNodalBounds" / "Draft.lean"
challenge = root / "palomar" / "NetworkNodalBounds" / "Challenge.lean"
text = source.read_text()
generated, count = re.subn(
    r" := by\n(?:(?: +[^\n]*)?\n)+?(?=\n(?:/--|end ))", " := by\n  sorry\n", text
)
if count != 6:
    raise ValueError(f"Expected six theorem bodies, found {count}")
if "--check" in sys.argv:
    if challenge.read_text() != generated:
        raise SystemExit("Challenge is out of date")
else:
    challenge.write_text(generated)
