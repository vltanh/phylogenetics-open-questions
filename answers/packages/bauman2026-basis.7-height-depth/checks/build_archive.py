"""Write the standalone, deterministic Palomar source archive and checksum."""
import hashlib
import json
from pathlib import Path
import re
import zipfile


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    palomar = root / "lean/palomar/HeightDepth"
    challenge = palomar / "Challenge.lean"
    verified = root / "lean/HeightDepth/Verified.lean"
    interfaces = [dict(re.findall(r"(?ms)^theorem (\w+)(.*?) := by", path.read_text()))
                  for path in (challenge, verified)]
    assert interfaces[0] == interfaces[1], "Challenge and Solution signatures differ"
    config = json.loads((palomar / "comparator.json").read_text())
    assert config["theorem_names"] == ["HeightDepthDraft." + name for name in interfaces[0]]
    assert "public import HeightDepth.Verified" in (palomar / "Solution.lean").read_text()
    output = root / "palomar-source.zip"
    material = ("checks", "code", "docs", "lean")
    top_level = ("LICENSE", "README.md", "RESEARCH_NOTE.md", "VERIFICATION.md")
    paths = [root / name for name in top_level]
    ignored = {".lake", "__pycache__"}
    for directory in material:
        paths.extend(path for path in (root / directory).rglob("*")
                     if path.is_file() and not ignored.intersection(path.relative_to(root).parts))
    with zipfile.ZipFile(output, mode="w") as archive:
        for path in sorted(paths):
            stamp = zipfile.ZipInfo(path.relative_to(root).as_posix(), (2026, 12, 3, 0, 0, 0))
            stamp.create_system = 3
            stamp.external_attr = 0o100644 << 16
            archive.writestr(stamp, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED,
                             compresslevel=9)
    checksum = hashlib.sha256(output.read_bytes()).hexdigest()
    (root / "palomar-source.sha256").write_text(f"{checksum}  {output.name}\n")
