"""Generate Challenge and Solution from the proved local exclusion quartet statements."""

import re
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "ExclusionQuartets"
challenge_namespace = "ExclusionQuartetsChallenge"
main = (lean / theory / "Main.lean").read_text()
body = main.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
signatures = re.findall(r"(?ms)^theorem .*? := by\n", body)
imports = f"module\n\npublic import {theory}.Defs\n"
options = "set_option autoImplicit false\n\npublic noncomputable section\n\n"
namespace = f"namespace {challenge_namespace}\n\nopen {theory}\n"
ending = f"\nend {challenge_namespace}\n"
challenge = (
    imports + "\n" + options + namespace + "open Filter\n\n"
    + "\n".join(signature + "  sorry\n" for signature in signatures) + ending
)
solution = imports + f"import all {theory}.Defs\n\n" + options + namespace + body + ending
for filename, content in (("Challenge.lean", challenge), ("Solution.lean", solution)):
    (lean / "palomar" / theory / filename).write_text(content)
