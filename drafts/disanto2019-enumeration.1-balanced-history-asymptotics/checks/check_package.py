#!/usr/bin/env python3
"""Check statement fidelity, metadata and archive integrity, without running Lean."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "lean/BalancedHistory"
PAL = ROOT / "lean/palomar/BalancedHistory"


def uncomment(source):
    source = re.sub(r"/\-.*?\-/", "", source, flags=re.S)
    return re.sub(r"--[^\n]*", "", source)


def headers(source):
    return {
        match.group(1): re.sub(r"\s+", " ", match.group(0)).strip()
        for match in re.finditer(
            r"^theorem\s+(\w+)\b.*?(?=\s*:=)", uncomment(source), re.M | re.S
        )
    }


def main():
    library = "\n".join(path.read_text() for path in sorted(LIB.glob("*.lean")))
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    expected = json.loads((ROOT / "checks/targets.json").read_text())
    config = json.loads((PAL / "comparator.json").read_text())
    names = {item["name"] for item in expected}
    implementation_headers = headers(library)
    challenge_headers = headers(challenge)
    solution_headers = headers(solution)
    assert names == set(challenge_headers) == set(solution_headers)
    assert names == {name.split(".")[-1] for name in config["theorem_names"]}
    for target in expected:
        name = target["name"]
        declared = re.sub(r"\s+", " ", target["header"]).strip()
        assert declared == implementation_headers[name] == challenge_headers[name] == solution_headers[name], name
    assert challenge.splitlines()[0] == "import BalancedHistory.Defs"
    assert "import BalancedHistory.Challenge" not in solution
    assert len(re.findall(r"\bsorry\b", uncomment(challenge))) == len(names) == 13
    for path in [*LIB.glob("*.lean"), PAL / "Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", uncomment(path.read_text())), path
    defs = (LIB / "Defs.lean").read_text()
    assert uncomment(defs).strip().splitlines()[0] == "import Mathlib"
    assert not re.search(r"^(theorem|lemma|axiom)\s", uncomment(defs), re.M)
    assert config["challenge_module"] == "BalancedHistory.Challenge"
    assert config["solution_module"] == "BalancedHistory.Solution"
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert config["enable_nanoda"] is True
    metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert {item["lean"] for item in metadata["alignment"]["statements"]} == set(config["theorem_names"])
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    assert manifest["name"] == "BalancedHistory"
    assert any(
        item["name"] == "mathlib" and item["inputRev"] == "v4.37.0-rc1"
        and item["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
        for item in manifest["packages"]
    )
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    audit = (ROOT / "lean/scripts/Audit.lean").read_text()
    assert all("BalancedHistory." + name in audit for name in names)
    archive_members = None
    archive_path = ROOT / "submission.zip"
    if archive_path.exists():
        lines = (ROOT / "MANIFEST.sha256").read_text().splitlines()
        source_paths = []
        for line in lines:
            digest, relative = line.split("  ", 1)
            path = ROOT / relative
            assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, relative
            source_paths.append(path)
        source_paths.append(ROOT / "MANIFEST.sha256")
        with zipfile.ZipFile(archive_path) as archive:
            assert archive.testzip() is None
            expected_members = {ROOT.name + "/" + path.relative_to(ROOT).as_posix() for path in source_paths}
            assert set(archive.namelist()) == expected_members
            for path in source_paths:
                member = ROOT.name + "/" + path.relative_to(ROOT).as_posix()
                assert archive.read(member) == path.read_bytes(), member
            archive_members = len(expected_members)
        digest = (ROOT / "submission.sha256").read_text().split()[0]
        assert hashlib.sha256(archive_path.read_bytes()).hexdigest() == digest
    print(json.dumps({
        "synchronized_targets": len(names),
        "implementation_admissions": 0,
        "intentional_challenge_holes": len(names),
        "metadata_schema": "v0.4 valid",
        "archive_members_verified": archive_members,
        "lean_compiled": False,
        "comparator_run": False,
    }, indent=2))


if __name__ == "__main__":
    main()
