#!/usr/bin/env python3
"""Build a reproducible source archive or verify its bytes and draft targets."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "lean/palomar/HotNoisyCore"
MANIFEST = "SOURCE_MANIFEST.sha256"
ARCHIVE = "submission.zip"
METADATA = "SUBMISSION.json"


def draft_targets():
    library = (ROOT / "lean/HotNoisyCore/Main.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    targets = re.findall(r"^theorem (\w+)", library, re.MULTILINE)
    assert len(targets) == library.count("  sorry") == challenge.count("  sorry")
    template = library.replace(
        "namespace HotNoisyCore\n", "namespace HotNoisyCoreChallenge\n\nopen HotNoisyCore\n"
    ).replace("end HotNoisyCore\n", "end HotNoisyCoreChallenge\n")
    assert template == challenge
    arguments = {
        "sharedPairs": " h t x y",
        "columnOrder": " h t hh ht",
        "binaryCount": " a b r hr ha hb",
        "shuffleRecurrence": " m hm counts first last e hasLast",
        "prefixMinimum": " word counts first last a",
        "thresholdOptimal": " word tau positive atMostOne",
        "classwiseOptimal": " classes tau positive atMostOne",
    }
    solution_template = re.sub(
        r"(theorem (\w+)[\s\S]*?:= by\n)  sorry",
        lambda match: match[1] + "  exact HotNoisyCore." + match[2] + arguments[match[2]],
        challenge.replace("import HotNoisyCore.Defs", "import HotNoisyCore.Main"),
    )
    assert solution_template == solution
    comparator = json.loads((PALOMAR / "comparator.json").read_text())
    assert comparator["theorem_names"] == ["HotNoisyCoreChallenge." + name for name in targets]
    return len(targets)


def source_files():
    allowed_suffixes = {".md", ".py", ".lean", ".yaml", ".json", ".toml", ".tex", ".pdf"}
    return {
        path.relative_to(ROOT).as_posix(): path.read_bytes()
        for path in sorted(ROOT.rglob("*"))
        if path.is_file()
        and not {".lake", "__pycache__"}.intersection(path.parts)
        and path.name not in {MANIFEST, ARCHIVE, METADATA}
        and (path.suffix in allowed_suffixes or path.name in {"LICENSE", "lean-toolchain"})
    }


def write_archive(path, sources):
    with ZipFile(path, "w") as archive:
        for name, data in sources.items():
            entry = ZipInfo(name, (2026, 12, 3, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    targets = draft_targets()
    sources = source_files()
    manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in sources.items())
    sources[MANIFEST] = manifest.encode()
    path = ROOT / ARCHIVE
    if args.check:
        assert (ROOT / MANIFEST).read_text() == manifest
        with ZipFile(path) as archive:
            assert sorted(archive.namelist()) == sorted(sources)
            for name, data in sources.items():
                assert archive.read(name) == data
    else:
        (ROOT / MANIFEST).write_text(manifest)
        write_archive(path, sources)
    metadata = {
        "question": "dress2008.3",
        "archive": ARCHIVE,
        "sha256": sha256(path.read_bytes()).hexdigest(),
        "project_path": "lean",
        "challenge_module": "HotNoisyCore.Challenge",
        "solution_module": "HotNoisyCore.Solution",
        "comparator": "lean/palomar/HotNoisyCore/comparator.json",
        "targets": targets,
        "formal_status": "Seven draft proof obligations. Lean and Comparator deferred.",
        "external_submission": False,
    }
    if args.check:
        assert json.loads((ROOT / METADATA).read_text()) == metadata
    else:
        (ROOT / METADATA).write_text(json.dumps(metadata, indent=2) + "\n")
    print(f"{len(sources)} files, {targets} draft targets, SHA-256 {metadata['sha256']}")


if __name__ == "__main__":
    main()
