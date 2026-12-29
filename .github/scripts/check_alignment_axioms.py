"""Reject any nonstandard axiom reported by the selected Lean audit."""
import pathlib
import re
import sys

text = pathlib.Path(sys.argv[1]).read_text()
reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text, re.S)
assert reports or "does not depend on any axioms" in text, "No axiom audit output"
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = {name.strip() for report in reports for name in report.split(",") if name.strip()}
assert found <= allowed, f"Unapproved axioms: {sorted(found - allowed)}"
print(f"PASS: {len(reports)} audited declarations; standard axioms only")
