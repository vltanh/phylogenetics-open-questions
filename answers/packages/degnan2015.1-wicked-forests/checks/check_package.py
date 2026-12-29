"""Validate metadata, shared definitions and the proof interfaces."""

from pathlib import Path
import json
import re
import subprocess
import sys
import tomllib

import jsonschema
import yaml


if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
pal = lean / "palomar/WickedForests"
subprocess.run([sys.executable, "-B", str(root / "checks/sync_palomar.py"), "--check"], check=True)
metadata = yaml.safe_load((pal / "formalization.yaml").read_text())
jsonschema.validate(metadata, json.loads((root / "checks/palomar-v0.4.schema.json").read_text()))
for source in metadata["sources"]:
    if source["type"] == "original-proof":
        assert source["relationship"] == "other"
        assert all(s["relationship"] in {"background", "other"} for s in metadata["sources"])
status = metadata["status"]
assert status["compiled"] and status["sorry_count"] == status["sorry_in_definitions"] == 0
config = json.loads((pal / "comparator.json").read_text())
assert set(status["axioms"]) == set(config["permitted_axioms"]) == {
    "propext", "Classical.choice", "Quot.sound"}
targets = json.loads((lean / "scripts/targets.json").read_text())
names = ["WickedForests." + name for _, name, _ in targets]
assert config["theorem_names"] == names and config["enable_nanoda"]
assert config["challenge_module"] == "WickedForests.Challenge"
assert config["solution_module"] == "WickedForests.Solution"
assert len(names) == len(set(names))
for (module, name, label), decl, claim, statement in zip(
        targets, names, status["main_results"], metadata["alignment"]["statements"], strict=True):
    assert claim["declaration"] == statement["lean"] == decl
    assert statement["source"] == label and statement["module"] == config["solution_module"]
    assert statement["status"] == "formalized" and claim["sorry_count"] == 0
    assert claim["file"] == "palomar/WickedForests/Solution.lean"
    assert lean / claim["comparator_config"] == pal / "comparator.json"
    local = name.split(".")[-1]
    assert re.search(r"^theorem " + re.escape(local) + r"\b", (lean / claim["file"]).read_text(), re.M)
    source = lean / "WickedForests" / (module + ".lean")
    prefix = "" if module == "Finite" else "Proofs."
    assert re.search(r"^theorem " + re.escape(prefix + local) + r"\b", source.read_text(), re.M)
for path in [lean / "WickedForests/Defs.lean", pal / "Challenge.lean"]:
    code = path.read_text()
    imports = re.findall(r"^(?:public )?import (\S+)", code, re.M)
    assert imports and all(i == "Std" or i.startswith("Mathlib.") for i in imports)
    if path.name == "Challenge.lean":
        assert code.count(" := by sorry\n") == len(names)
        assert len(code.splitlines()) <= 1000 and len(code.encode()) <= 100 * 1024
    else:
        assert not re.search(r"^(?:theorem|lemma) ", code, re.M)
for path in lean.rglob("*.lean"):
    if ".lake" not in path.parts:
        code = path.read_text()
        assert code.startswith("module\n") and len(code.splitlines()) <= 10_000, path
for path in [*sorted((lean / "WickedForests").glob("*.lean")), lean / "WickedForests.lean",
             pal / "Solution.lean", lean / "scripts/Check.lean", lean / "scripts/Audit.lean",
             lean / "scripts/Runtime.lean", lean / "scripts/FullEight.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx|unsafe)\b", path.read_text()), path
dependencies = tomllib.loads((lean / "lakefile.toml").read_text())["require"]
manifest = json.loads((lean / "lake-manifest.json").read_text())["packages"]
assert {p["name"]: p["rev"] for p in dependencies} == {
    "mathlib": next(p["rev"] for p in manifest if p["name"] == "mathlib")}
assert all(re.fullmatch("[a-f0-9]{40}", p["rev"]) for p in manifest)
print("Metadata, dependency pins, shared definitions, targets and proof sources agree.")
