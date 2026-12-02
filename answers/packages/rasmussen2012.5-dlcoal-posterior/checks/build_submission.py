"""Statically check declaration targets and reproduce the standalone Palomar source ZIP."""

import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import tomllib
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "DLCoalPosterior"


def check_sources():
    draft = (LEAN / "DLCoalPosterior/Main.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    assert challenge == solution
    assert draft.replace("namespace DLCoalPosterior\n", "namespace DLCoalPosteriorChallenge\n").replace(
        "end DLCoalPosterior\n", "end DLCoalPosteriorChallenge\n"
    ) == solution
    heads = re.findall(r"^theorem (\w+)", solution, re.MULTILINE)
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert config["theorem_names"] == [f"DLCoalPosteriorChallenge.{head}" for head in heads]
    hole_count = len(re.findall(r"^  sorry$", solution, re.MULTILINE))
    metadata = (PALOMAR / "formalization.yaml").read_text()
    assert len(heads) == hole_count == 9 and f"sorry_count: {hole_count}" in metadata
    for name in config["theorem_names"]:
        assert f'lean: "{name}"' in metadata
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    config = tomllib.loads((LEAN / "lakefile.toml").read_text())
    assert manifest["name"] == config["name"] == "DLCoalPosterior"
    assert all(re.fullmatch(r"[0-9a-f]{40}", package["rev"]) for package in manifest["packages"])
    assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == config["require"][0]["rev"]
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")


def archive():
    sources = {"LICENSE": ROOT / "LICENSE", "docs/paper.pdf": ROOT / "docs/paper.pdf",
               "docs/paper.tex": ROOT / "docs/paper.tex", "docs/CREDITS.md": ROOT / "docs/CREDITS.md", "docs/SOURCES.md": ROOT / "docs/SOURCES.md"}
    sources.update({p.relative_to(LEAN).as_posix(): p for p in LEAN.rglob("*")
                    if p.is_file() and ".lake" not in p.relative_to(LEAN).parts})
    data = BytesIO()
    with ZipFile(data, "w", compression=ZIP_DEFLATED, compresslevel=9) as bundle:
        for name, path in sorted(sources.items()):
            info = ZipInfo(name)
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            bundle.writestr(info, path.read_bytes(), compresslevel=9)
    result = data.getvalue()
    with ZipFile(BytesIO(result)) as bundle:
        assert bundle.testzip() is None
        assert set(bundle.namelist()) == set(sources)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    check_sources()
    data = archive()
    checksum = f"{sha256(data).hexdigest()}  submission.zip\n"
    if args.check:
        assert (ROOT / "submission.zip").read_bytes() == data
        assert (ROOT / "submission.sha256").read_text() == checksum
    else:
        (ROOT / "submission.zip").write_bytes(data)
        (ROOT / "submission.sha256").write_text(checksum)
    print("Pinned source, nine draft theorem targets and standalone archive verified")
