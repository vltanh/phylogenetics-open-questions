"""Generate the standalone Challenge from the registered proved statements."""

import json
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "ErasureCompleteness"
directory = lean / "palomar" / theory
source = (lean / theory / "Main.lean").read_text()
config = json.loads((directory / "comparator.json").read_text())
statements = []

for qualified_name in config["theorem_names"]:
    namespace, name = qualified_name.split(".")
    if namespace != theory:
        raise ValueError(f"Unexpected theorem namespace: {qualified_name}")
    start = source.index(f"\ntheorem {name} ") + 1
    stop = source.index(" := by\n", start)
    statements.append(source[start:stop] + " := by\n  sorry")

challenge = (
    f"import {theory}.Defs\n\nopen Filter\nopen scoped BigOperators Classical Topology\n\nnamespace {theory}\n\n"
    + "\n\n".join(statements)
    + f"\n\nend {theory}\n"
)
(directory / "Challenge.lean").write_text(challenge)
