#!/usr/bin/env python3
"""Check source admissions, exact interfaces, metadata, archive bytes and hashes."""
from pathlib import Path
from hashlib import sha256
import json
import re
import subprocess
import sys
import zipfile
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]


def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_interfaces.py"), "--check"], check=True)
    checked = 0
    for path in (ROOT / "lean").rglob("*.lean"):
        if ".lake" in path.parts or path.name == "Challenge.lean":
            continue
        text = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", text), path
        checked += 1
    schema = json.loads((ROOT / "research/formalization-v0.4.schema.json").read_text())
    metadata = yaml.safe_load((ROOT / "lean/palomar/BiconvexInput/formalization.yaml").read_text())
    jsonschema.validate(metadata, schema)
    assert metadata["status"]["sorry_count"] == 0
    record = json.loads((ROOT / "checks/integration-verification.json").read_text())
    assert record["catalogue_status"] == "Partial"
    assert record["lean"]["full_build"] == "passed"
    assert record["lean"]["original_targets"] == 10
    assert record["lean"]["enforcing_declaration_audit"] == 235
    config = json.loads((ROOT / "lean/palomar/BiconvexInput/comparator.json").read_text())
    assert len(config["theorem_names"]) == 10
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == config["theorem_names"]
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    manifest = {}
    for line in (ROOT / "MANIFEST.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        assert not name.startswith("/") and ".." not in Path(name).parts
        assert sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
        manifest[name] = digest
    archive_path = ROOT / "palomar-submission.zip"
    with zipfile.ZipFile(archive_path) as archive:
        assert archive.testzip() is None
        expected = {f"{ROOT.name}/{name}" for name in manifest} | {f"{ROOT.name}/MANIFEST.sha256"}
        assert set(archive.namelist()) == expected
        for entry in archive.namelist():
            rel = entry.removeprefix(f"{ROOT.name}/")
            assert archive.read(entry) == (ROOT / rel).read_bytes(), rel
    assert sha256(archive_path.read_bytes()).hexdigest() == (ROOT / "palomar-submission.zip.sha256").read_text().split()[0]
    subprocess.run([sys.executable, str(ROOT / "checks/build_package.py"), "--check"], check=True)
    print(f"Passed {checked} proof/audit source files, v0.4 metadata, {len(manifest)} manifest hashes and archive integrity.")


if __name__ == "__main__":
    main()
