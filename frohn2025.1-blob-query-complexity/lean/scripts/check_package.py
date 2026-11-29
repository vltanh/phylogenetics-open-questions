"""Check independent definitions, statement identity, and proof hygiene."""

from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "BlobQueries/Defs.lean").read_text().strip()
challenge = (root / "palomar/BlobQueries/Challenge.lean").read_text()
solution = (root / "palomar/BlobQueries/Solution.lean").read_text()
assert challenge.startswith(defs), "Challenge definitions differ from library"
config = json.loads((root / "palomar/BlobQueries/comparator.json").read_text())
for full_name in config["theorem_names"]:
    name = full_name.rsplit(".", 1)[1]
    def statement(text):
        start = text.index("theorem " + name + " ")
        end = text.index(":= by", start)
        return text[start:end]
    assert statement(challenge) == statement(solution), name
for path in list((root / "BlobQueries").glob("*.lean")) + [root / "palomar/BlobQueries/Solution.lean"]:
    text = path.read_text()
    # Strip block and line comments before looking for forbidden declarations.
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), path
    assert text.lstrip().startswith("module"), path
print(f"Definitions and {len(config['theorem_names'])} Challenge/Solution statements match; proof sources clean.")
