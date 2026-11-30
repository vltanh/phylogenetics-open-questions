#!/usr/bin/env python3
"""Build a deterministic, self-contained preparation archive after the PDF exists."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
assert (root/"docs/paper.pdf").is_file(), "Build and review the paper PDF first."
out = root/"submission.zip"
excluded_suffixes = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".dvi", ".xdv", ".pyc", ".zip", ".sha256"}
files = [p for p in sorted(root.rglob("*")) if p.is_file()
         and not any(part in {".lake", "__pycache__"} for part in p.relative_to(root).parts)
         and p.suffix not in excluded_suffixes]
with ZipFile(out, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
    for p in files:
        info = ZipInfo(root.name+"/"+p.relative_to(root).as_posix(), (2026, 11, 29, 0, 0, 0))
        info.compress_type = ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        z.writestr(info, p.read_bytes())
with ZipFile(out) as z:
    assert z.testzip() is None
    for p in files:
        assert z.read(root.name+"/"+p.relative_to(root).as_posix()) == p.read_bytes()
digest = sha256(out.read_bytes()).hexdigest()
(root/"submission.sha256").write_text(digest+"  submission.zip\n")
print(f"Packaged and byte-checked {len(files)} files; sha256 {digest}")
