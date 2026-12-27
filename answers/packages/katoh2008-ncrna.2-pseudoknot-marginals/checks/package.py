"""Rebuild the deterministic source archive and checksum."""

import hashlib
import json
from pathlib import Path
import re
import zipfile


def main():
    root = Path(__file__).resolve().parents[1]
    palomar = root / "lean/palomar/PseudoknotMarginals"
    config = json.loads((palomar / "comparator.json").read_text())
    challenge = (palomar / "Challenge.lean").read_text()
    proofs = (root / "lean/PseudoknotMarginals/Main.lean").read_text()
    pattern = r"(?ms)^theorem (\w+)(.*?) := by"
    signatures = re.findall(pattern, challenge)
    assert signatures == re.findall(pattern, proofs)
    assert [f"PseudoknotMarginalsChallenge.{name}" for name, _ in signatures] == config["theorem_names"]
    assert (palomar / "Solution.lean").read_text().strip() == "import PseudoknotMarginals.Main"
    archive_path = root / "submission.zip"
    excluded = {archive_path.name, "SHA256SUMS"}
    with zipfile.ZipFile(archive_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in sorted(root.rglob("*")):
            relative = path.relative_to(root)
            if (path.name in excluded or not path.is_file()
                    or any(part in {".lake", "__pycache__"} for part in relative.parts)):
                continue
            info = zipfile.ZipInfo(relative.as_posix(), (2026, 12, 3, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes(), compresslevel=9)
    digest = hashlib.sha256(archive_path.read_bytes()).hexdigest()
    (root / "SHA256SUMS").write_text(f"{digest}  {archive_path.name}\n")


if __name__ == "__main__":
    main()
