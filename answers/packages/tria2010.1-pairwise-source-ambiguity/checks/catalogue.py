"""Check the manifests, statement exports and local formalization metadata."""
import json
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")


def run():
    here = Path(__file__).resolve()
    root = here.parents[1]
    lean = root / "lean"
    pal = lean / "palomar" / "PairwiseAmbiguity"
    metadata = (pal / "formalization.yaml").read_text()
    config = json.loads((pal / "comparator.json").read_text())
    expected = config["theorem_names"]
    assert re.findall(r"^\s+lean: (\S+)$", metadata, re.M) == expected
    assert len(set(expected)) == len(expected)
    signatures = []
    for filename in ["Challenge", "Solution"]:
        text = (pal / (filename + ".lean")).read_text()
        names = re.findall(r"^theorem (\w+)", text, re.M)
        assert ["PairwiseAmbiguityChallenge." + name for name in names] == expected
        assert re.search(r"^namespace PairwiseAmbiguityChallenge$", text, re.M)
        assert text.count("  sorry\n") == (len(names) if filename == "Challenge" else 0)
        assert not re.search(r"^axiom ", text, re.M)
        signatures.append(re.findall(r"^theorem (\w+)([\s\S]*?) := by\n", text, re.M))
    assert signatures[0] == signatures[1] and len(signatures[0]) == len(expected)
    pins = {p["name"]: p["rev"] for p in json.loads(
        (lean / "lake-manifest.json").read_text())["packages"]}
    assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
    assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()
    subprocess.run([sys.executable, "-B", str(lean / "scripts/sync_challenge_defs.py"), "--check"],
                   check=True)
    if "--schema" in sys.argv:
        import jsonschema
        import yaml
        schema = json.loads(here.with_name("palomar-v0.4.schema.json").read_text())
        doc = yaml.safe_load(metadata)
        jsonschema.validate(doc, schema)
        assert doc["status"]["axioms"] == config["permitted_axioms"]
        assert not doc["status"]["sorry_count"] and not doc["status"]["sorry_in_definitions"]
        mapping = doc["alignment"]
        rows = mapping["statements"]
        assert [item["lean"] for item in rows] == expected
        assert all(item["module"] == config["solution_module"]
                   and item["status"] == "formalized" for item in rows)
        assert all(n.startswith(mapping["namespace"] + ".") for n in expected)
        table = (root / "docs/theorem-map.tsv").read_text().splitlines()[1:]
        assert [(item["source"], item["lean"]) for item in rows] == [
            (row.split("\t")[0], row.split("\t")[2]) for row in table]
        assert doc["status"]["compiled"] is True
        assert doc["status"]["question_status"] == "Partial"
        assert doc["status"]["result_status"] == "Partial"
        assert doc["review"]["status"] == "AI reviewed and Lean verified"
    print("Checked target exports, metadata and pinned manifest.")


if __name__ == "__main__":
    run()
