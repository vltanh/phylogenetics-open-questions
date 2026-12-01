#!/usr/bin/env python3
"""Static package checks. This script does not execute Lean or its kernel."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "GeneralRF"


def shared(text: str) -> str:
    return text.split("-- BEGIN SHARED DEFINITIONS", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1
    )[0]


def code_only(text: str) -> str:
    """Strip nested block and line comments for admission checks."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            stop = text.find("\n", i)
            i = len(text) if stop < 0 else stop
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(out)


def headers(text: str) -> dict[str, str]:
    return {
        match.group(1): " ".join(match.group(0).split())
        for match in re.finditer(r"\btheorem\s+(\w+)\b[\s\S]*?:= by", code_only(text))
    }


def main() -> None:
    defs = (LEAN / "GeneralRF" / "Defs.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert shared(defs) == shared(challenge), "Shared definitions drifted"
    assert "public import Mathlib" in challenge
    assert not re.search(r"import\s+GeneralRF", challenge)
    target_names = [name.rsplit(".", 1)[1] for name in config["theorem_names"]]
    ch, sh = headers(challenge), headers(solution)
    assert list(ch) == list(sh) == target_names
    assert ch == sh, "Challenge/Solution statement headers differ"
    library = "\n".join(p.read_text() for p in sorted((LEAN / "GeneralRF").glob("*.lean")))
    lh = headers(library)
    assert all(ch[name] == lh[name] for name in target_names)
    forbidden = r"\b(?:sorry|admit|axiom|native_decide)\b"
    assert not re.search(forbidden, code_only(library + "\n" + solution))
    holes = re.findall(r"\bsorry\b", code_only(challenge))
    assert len(holes) == len(target_names) == 13
    assert config["definition_names"] == []
    assert config["enable_nanoda"] is True
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    metadata = (PALOMAR / "formalization.yaml").read_text()
    assert all(f'lean: "GeneralRFChallenge.{name}"' in metadata for name in target_names)
    verification = 'local-default-kernel-checked'
    assert f'verification: "{verification}"' in metadata
    assert metadata.count('status: kernel-checked') == len(target_names)
    assert (ROOT / "docs" / "paper.pdf").read_bytes().startswith(b"%PDF")
    archive = ROOT / "submission" / "GeneralRF-submission.zip"
    archive_files = None
    if archive.exists():
        with ZipFile(archive) as bundle:
            archive_files = len(bundle.namelist())
            for name in bundle.namelist():
                rel = Path(name).relative_to(ROOT.name)
                assert bundle.read(name) == (ROOT / rel).read_bytes(), f"Stale archive: {rel}"
        for line in (ROOT / "submission" / "SHA256SUMS").read_text().splitlines():
            digest, rel = line.split("  ", 1)
            assert hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() == digest, rel
    print(json.dumps({
        "status": "passed-static-source-and-package-checks",
        "target_count": len(target_names),
        "challenge_placeholders": len(holes),
        "library_and_solution_admissions": 0,
        "shared_definitions": "identical",
        "statement_headers": "identical-in-library-challenge-and-solution",
        "archive_files_verified": archive_files,
        "recorded_verification": verification,
    }, indent=2))


if __name__ == "__main__":
    main()
