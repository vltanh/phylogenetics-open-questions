"""Generate the archived challenge and solution modules."""

from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
lean = root / "lean" if (root / "lean/lakefile.toml").is_file() else root
module = "DefinitiveQuartets"
source = (lean / module / "Main.lean").read_text()
statements = re.findall(r"^theorem (\w+)([\s\S]*? := by)\n", source, re.MULTILINE)
challenge = """module

public import DefinitiveQuartets.Defs

public section

namespace DefinitiveQuartets

open scoped BigOperators

variable {Instance Query Reply Tree : Type}

"""
challenge += "\n\n".join(f"theorem {name}{signature}\n  sorry" for name, signature in statements)
challenge += "\n\nend DefinitiveQuartets\n"
palomar = lean / "palomar" / module
(palomar / "Challenge.lean").write_text(challenge)
(palomar / "Solution.lean").write_text(source)
