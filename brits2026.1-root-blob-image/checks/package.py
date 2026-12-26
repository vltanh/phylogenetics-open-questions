#!/usr/bin/env python3
"""Validate metadata and write a deterministic, independently checkable handoff."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zipfile
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
OMIT = {"submission.zip", "submission.zip.sha256", "SHA256SUMS"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_targets.py"), "--check"], check=True)
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/source_audit.py")], check=True)
    result = subprocess.check_output([sys.executable, str(ROOT / "checks/verify.py")], text=True)
    (ROOT / "checks/report.json").write_text(result)
    schema = json.loads((ROOT / "checks/formalization.schema.json").read_text())
    metadata = yaml.safe_load((ROOT / "lean/palomar/RootBlobImage/formalization.yaml").read_text())
    jsonschema.validate(metadata, schema)
    sys.path.insert(0, str(ROOT / "lean/scripts"))
    from sync_targets import TARGETS
    expected = ["RootBlobImageChallenge." + t[1] for t in TARGETS]
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == expected
    assert metadata["status"]["sorry_count"] == 0
    assert json.loads((ROOT / "lean/lake-manifest.json").read_text())["name"] == "RootBlobImage"
    assert (ROOT / "docs/paper.pdf").is_file(), "rendered paper missing"
    files = sorted(p for p in ROOT.rglob("*") if p.is_file() and p.name not in OMIT
                   and "__pycache__" not in p.parts and ".lake" not in p.parts)
    lines = [f"{sha(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}" for p in files]
    (ROOT / "SHA256SUMS").write_text("\n".join(lines) + "\n")
    files.append(ROOT / "SHA256SUMS")
    target = ROOT / "submission.zip"
    with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files):
            name = ROOT.name + "/" + p.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    digest = sha(target.read_bytes())
    (ROOT / "submission.zip.sha256").write_text(digest + "  submission.zip\n")
    with zipfile.ZipFile(target) as z:
        for p in files:
            assert z.read(ROOT.name + "/" + p.relative_to(ROOT).as_posix()) == p.read_bytes()
    print(json.dumps({"archive": target.name, "sha256": digest, "files": len(files),
                      "schema": "official v0.4 passed", "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
