"""Check independent definitions, statement identity, and proof hygiene."""

from pathlib import Path
import json
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")

root = Path(__file__).resolve().parents[1]
challenge = (root / "palomar/PairwiseAmbiguity/Challenge.lean").read_text()
solution = (root / "palomar/PairwiseAmbiguity/Solution.lean").read_text()
subprocess.run([sys.executable, str(root / "scripts/sync_challenge_defs.py"), "--check"], check=True)
imports = re.findall(r"^public import PairwiseAmbiguity\.(\w+)$", challenge, re.M)
assert imports and all(s.endswith("Defs") for s in imports), "Challenge imports project proofs"
assert len(challenge.splitlines()) <= 1000, "Challenge exceeds Palomar line limit"
assert len(challenge.encode()) <= 100 * 1024, "Challenge exceeds Palomar byte limit"
config = json.loads((root / "palomar/PairwiseAmbiguity/comparator.json").read_text())
targets = json.loads((root / "scripts/targets.json").read_text())
assert [f"PairwiseAmbiguityChallenge.{r['name']}" for r in targets] == config["theorem_names"]
for row in targets:
    src = (root / "PairwiseAmbiguity" / (row["module"] + ".lean")).read_text()
    short = row["reference"].rsplit(".", 1)[-1]
    assert f"theorem {short} " in src or f"theorem {short}\n" in src
    assert f"`{row['source']}`" in src
for full_name in config["theorem_names"]:
    name = full_name.rsplit(".", 1)[1]
    def statement(text):
        start = text.index("theorem " + name + " ")
        end = text.index(":= by", start)
        return text[start:end]
    assert statement(challenge) == statement(solution), name
for path in list((root / "PairwiseAmbiguity").glob("*.lean")) + [root / "palomar/PairwiseAmbiguity/Solution.lean"]:
    text = path.read_text()
    # Strip block and line comments before looking for forbidden declarations.
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), path
    assert text.lstrip().startswith("module"), path
print("PASS challenge definitions, statement identity and proof hygiene")
