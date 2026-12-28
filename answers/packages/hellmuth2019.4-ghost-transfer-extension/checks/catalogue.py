"""Check the manifests, statement exports and local formalization metadata."""
import json
from pathlib import Path
import re
import subprocess
import sys


def run():
    here = Path(__file__).resolve()
    root = here.parents[1]
    lean = root / "lean"
    pal = lean / "palomar" / "GhostTransfer"
    metadata = (pal / "formalization.yaml").read_text()
    config = json.loads((pal / "comparator.json").read_text())
    expected = config["theorem_names"]
    assert re.findall(r"^\s+lean: (\S+)$", metadata, re.M) == expected
    assert len(set(expected)) == len(expected)
    for filename in ["Challenge", "Solution"]:
        text = (pal / (filename + ".lean")).read_text()
        names = re.findall(r"^theorem (\w+)", text, re.M)
        assert ["GhostTransferChallenge." + name for name in names] == expected
        assert re.search(r"^namespace GhostTransferChallenge$", text, re.M)
        assert text.count("  sorry\n") == (len(names) if filename == "Challenge" else 0)
        assert not re.search(r"^axiom ", text, re.M)
    pins = {p["name"]: p["rev"] for p in json.loads(
        (lean / "lake-manifest.json").read_text())["packages"]}
    assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
    assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()
    subprocess.run([sys.executable, "-B", str(here.with_name("sync_palomar.py")), "--check"],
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
        assert [mapping["namespace"] + "." + n
                for item in mapping["statements"] for n in item["lean"]] == expected
        table = (root / "docs/theorem-map.tsv").read_text().splitlines()[1:]
        assert [(item["source"], mapping["namespace"] + "." + n)
                for item in mapping["statements"] for n in item["lean"]] == [
                    (row.split("\t")[0], row.split("\t")[2]) for row in table]
        assert mapping["verification_status"] == "Lean verified"
        assert doc["review"]["status"] == "AI reviewed and Lean verified"
    print("Checked target exports, metadata and pinned manifest.")


if __name__ == "__main__":
    run()
