#!/usr/bin/env python3
"""Synchronize Palomar declarations and make/check the reproducible source archive.

This validates source text and package metadata; it does not run Lean.
Metadata validation additionally needs PyYAML and jsonschema.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
NAME = "PosteriorOptimality"
PALOMAR = LEAN / "palomar" / NAME
VARS = """variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
"""


def explicit_args(header: str) -> list[str]:
    """Read only outer declaration binders, preserving the exact source type."""
    tail = header.split(None, 2)[2].lstrip()
    args = []
    while tail and tail[0] in "({[":
        opener = tail[0]
        closer = {"(": ")", "{": "}", "[": "]"}[opener]
        depth = 0
        stop = None
        for index, char in enumerate(tail):
            if char == opener:
                depth += 1
            elif char == closer:
                depth -= 1
                if depth == 0:
                    stop = index
                    break
        assert stop is not None, header
        binder = tail[1:stop]
        if opener == "(":
            args.extend(binder.split(":", 1)[0].split())
        tail = tail[stop + 1:].lstrip()
    assert tail.startswith(":"), header
    return args


def declarations():
    answer = []
    for filename in ("Flows.lean", "Variational.lean"):
        text = (LEAN / NAME / filename).read_text()
        for match in re.finditer(r"^theorem\s+(\w+)\b([\s\S]*?)\s*:=", text, re.M):
            header = "theorem " + match.group(1) + match.group(2)
            answer.append((match.group(1), header, explicit_args(header)))
    assert len({name for name, _, _ in answer}) == len(answer)
    return answer


def expected_targets():
    definitions = (LEAN / NAME / "Defs.lean").read_text()
    shared = definitions.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1]
    shared = shared.split("-- END SHARED DEFINITIONS", 1)[0].rstrip()
    prefix = "module\n\npublic import Mathlib\n\n@[expose] public section\n\n"
    context = f"namespace {NAME}Challenge\n\nopen {NAME}\nopen scoped BigOperators\n\n{VARS}\n"
    challenge = prefix + shared + "\n\n" + context
    solution = f"module\n\npublic import {NAME}.Main\n\n@[expose] public section\n\n" + context
    names = []
    for name, header, args in declarations():
        names.append(f"{NAME}Challenge.{name}")
        challenge += header + " := by\n  sorry\n\n"
        solution += header + f" := by\n  exact {NAME}.{name} " + " ".join(args) + "\n\n"
    challenge += f"end {NAME}Challenge\n"
    solution += f"end {NAME}Challenge\n"
    comparator = {
        "challenge_module": f"{NAME}.Challenge",
        "solution_module": f"{NAME}.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = f"module\n\npublic import {NAME}.Main\n\n"
    audit += "-- Run with `lake env lean scripts/Audit.lean` after compilation.\n"
    audit += "-- No axiom-output claim is made by the static package check.\n"
    audit += "\n".join(f"#print axioms {NAME}.{name}" for name, _, _ in declarations()) + "\n"
    return {
        PALOMAR / "Challenge.lean": challenge.encode(),
        PALOMAR / "Solution.lean": solution.encode(),
        PALOMAR / "comparator.json": (json.dumps(comparator, indent=2) + "\n").encode(),
        LEAN / "scripts" / "Audit.lean": audit.encode(),
    }


def package_files():
    excluded = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
    suffixes = {".aux", ".log", ".out", ".pyc", ".synctex.gz"}
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if not path.is_file() or path.name in excluded or path.suffix in suffixes:
            continue
        if any(part.startswith(".") or part == "__pycache__" for part in rel.parts):
            continue
        yield path, rel.as_posix()


def archive_bytes(files, manifest):
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path, name in files:
            info = zipfile.ZipInfo(f"{ROOT.name}/{name}", (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes())
        info = zipfile.ZipInfo(f"{ROOT.name}/MANIFEST.sha256", (2026, 11, 29, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, manifest)
    return stream.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="validate without changing files")
    options = parser.parse_args()
    for path, content in expected_targets().items():
        if options.check:
            assert path.read_bytes() == content, f"Out-of-sync generated target: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
    for path in LEAN.rglob("*.lean"):
        if path.name == "Challenge.lean":
            continue
        code = re.sub(r"/\-[\s\S]*?\-/", "", path.read_text())
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), str(path)
    import yaml
    import jsonschema
    metadata = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks" / "formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert metadata["status"]["sorry_count"] == 0
    assert metadata["review"]["status"] == "agent-reviewed-uncompiled"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    results = json.loads((ROOT / "checks" / "results.json").read_text())
    assert results["lean_compiled"] is False
    assert (ROOT / "docs" / "paper.pdf").read_bytes().startswith(b"%PDF-")
    files = list(package_files())
    manifest = "".join(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + name + "\n"
                       for path, name in files).encode()
    archive = archive_bytes(files, manifest)
    digest = (hashlib.sha256(archive).hexdigest() + "  submission.zip\n").encode()
    outputs = {ROOT / "MANIFEST.sha256": manifest, ROOT / "submission.zip": archive,
               ROOT / "submission.sha256": digest}
    for path, content in outputs.items():
        if options.check:
            assert path.read_bytes() == content, f"Stale package: {path}"
        else:
            path.write_bytes(content)
    print(json.dumps({"status": "PASS", "theorem_targets": len(declarations()),
                      "archive_files": len(files) + 1, "lean_compiled": False,
                      "sha256": hashlib.sha256(archive).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
