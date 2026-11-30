#!/usr/bin/env python3
"""Build and verify a deterministic source/PDF/Palomar archive."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
OUT.mkdir(exist_ok=True)
members = {}
for path in sorted(ROOT.rglob("*")):
    rel = path.relative_to(ROOT)
    if not path.is_file() or any(x in {"submission", ".lake", "__pycache__"} for x in rel.parts):
        continue
    if path.suffix in {".aux", ".log", ".out", ".pyc"} or path.name.endswith(".synctex.gz"):
        continue
    members[str(rel)] = path.read_bytes()
hashes = "".join(hashlib.sha256(data).hexdigest() + "  " + name + "\n"
                 for name, data in members.items())
members["SHA256SUMS"] = hashes.encode()
archive = OUT / "submission.zip"
with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name, data in members.items():
        info = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
        info.external_attr = 0o100644 << 16
        info.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(info, data)
with zipfile.ZipFile(archive) as z:
    assert set(z.namelist()) == set(members)
    for name, data in members.items():
        assert z.read(name) == data
(OUT / "SHA256SUMS").write_text(hashes)
record = {"archive": "submission.zip", "members": len(members),
          "sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
          "all_members_byte_checked": True,
          "formal_status": "source-reviewed uncompiled draft; not submitted"}
(OUT / "manifest.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2))
