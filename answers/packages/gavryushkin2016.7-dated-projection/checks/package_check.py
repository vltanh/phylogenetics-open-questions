#!/usr/bin/env python3
"""Validate source synchronization, metadata, and archive."""
from pathlib import Path
import hashlib, json, re, subprocess, sys, zipfile
import yaml, jsonschema
ROOT = Path(__file__).resolve().parents[1]
def sha(data): return hashlib.sha256(data).hexdigest()
def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_submission.py"), "--check"], check=True)
    cfg = json.loads((ROOT / "lean/palomar/DatedProjection/comparator.json").read_text())
    targets = set(cfg["theorem_names"])
    assert targets and len(targets)==len(cfg["theorem_names"])
    assert cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    canonical = list((ROOT / "lean/DatedProjection").glob("*.lean"))
    solution = ROOT / "lean/palomar/DatedProjection/Solution.lean"
    for f in canonical + [solution]:
        source = f.read_text()
        assert not re.search(r"\b(sorry|admit)\b", source), f
        assert not re.search(r"^\s*(axiom|unsafe)\b", source, re.M), f
    challenge = (ROOT / "lean/palomar/DatedProjection/Challenge.lean").read_text()
    assert len(re.findall(r"^  sorry$", challenge, re.M)) == len(targets)
    assert re.findall(r"^import (.*)$", solution.read_text(), re.M) == ["Mathlib"]
    metadata = yaml.safe_load((ROOT / "lean/palomar/DatedProjection/formalization.yaml").read_text())
    schema = json.loads((ROOT / "verification/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    assert targets == {"DatedProjectionChallenge."+k for k in re.findall(r"^theorem (\w+)",challenge,re.M)}
    assert {t["declaration"] for t in metadata["status"]["main_results"]} <= targets
    print("All target interfaces, schema and dependency pins passed.")
    mf = ROOT / "MANIFEST.sha256"
    if mf.exists():
        records = {}
        for line in mf.read_text().splitlines():
            digest, path = line.split("  ", 1)
            assert sha((ROOT / path).read_bytes()) == digest, path
            records[path] = digest
        archive = ROOT / "submission.zip"
        if archive.exists():
            with zipfile.ZipFile(archive) as z:
                expected = {ROOT.name + "/" + x for x in records} | {ROOT.name + "/MANIFEST.sha256"}
                assert set(z.namelist()) == expected
                for name in expected:
                    assert z.read(name) == (ROOT / name.removeprefix(ROOT.name + "/")).read_bytes(), name
            digest, filename = (ROOT / "submission.zip.sha256").read_text().strip().split("  ", 1)
            assert filename == "submission.zip" and sha(archive.read_bytes()) == digest
            print("Archive membership, file content and checksums passed.")
if __name__ == "__main__": main()
