#!/usr/bin/env python3
"""Check source/package consistency without compiling or certifying Lean proofs.

This deliberately reports static evidence only. In particular, successful source
checks are not evidence that Lean elaboration, kernel checking, or the Palomar
comparator succeeded. Run the commands in each package's README for those gates.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import tomllib
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PACKAGES = (
    "thatte2006.4-critical-tkf-lengths",
    "matsen2008.3-pair-disentangling",
    "mcgahan2016.4-eigenvalue-ratio-crossings",
)


def lean_code(text: str) -> str:
    """Blank comments and strings, preserving positions and line breaks."""
    out = list(text)
    i, depth = 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i + 2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("/-", i):
            out[i:i + 2] = "  "
            depth = 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out[i:j] = " " * (j - i)
            i = j
        elif text[i] == '"':
            out[i] = " "
            i += 1
            while i < len(text):
                c = text[i]
                if c != "\n":
                    out[i] = " "
                i += 1
                if c == "\\" and i < len(text):
                    out[i] = " "
                    i += 1
                elif c == '"':
                    break
        else:
            i += 1
    if depth:
        raise ValueError("unterminated Lean block comment")
    return "".join(out)


DECL = re.compile(
    r"(?m)^\s*(?:(?:private|protected|public|noncomputable)\s+)*"
    r"(?:theorem|lemma)\s+([^\s:({]+)"
)


def signatures(code: str) -> dict[str, str]:
    """Collect written theorem signatures; this is not a Lean parser."""
    result: dict[str, str] = {}
    for match in DECL.finditer(code):
        name = match.group(1)
        depth = 0
        j = match.end()
        while j < len(code):
            c = code[j]
            if c in "([{⦃⟨":
                depth += 1
            elif c in ")] }⦄⟩".replace(" ", ""):
                depth -= 1
            elif code.startswith(":=", j) and depth == 0:
                break
            j += 1
        if j == len(code):
            raise ValueError(f"cannot locate proof body for {name}")
        if name in result:
            raise ValueError(f"ambiguous repeated short theorem name: {name}")
        result[name] = re.sub(r"\s+", " ", code[match.end():j]).strip()
    return result


def imports(code: str) -> list[str]:
    result = []
    for line in code.splitlines():
        match = re.match(r"\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$", line)
        if match:
            result.extend(match.group(1).split())
    return result


def local_module(lean_root: Path, name: str) -> Path | None:
    relative = Path(*name.split(".")).with_suffix(".lean")
    for base in (lean_root, lean_root / "palomar"):
        candidate = base / relative
        if candidate.is_file():
            return candidate
    return None


def challenge_closure(lean_root: Path, challenge: Path) -> list[Path]:
    seen: set[Path] = set()
    todo = [challenge]
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        for name in imports(lean_code(path.read_text())):
            target = local_module(lean_root, name)
            if target is not None:
                todo.append(target)
    return sorted(seen)


def check_package(name: str) -> dict:
    directory = ROOT / "drafts" / name
    lean_root = directory / "lean"
    for relative in ("README.md", "docs/paper.tex", "docs/paper.pdf",
                     "lean/lakefile.toml", "lean/lean-toolchain",
                     "lean/lake-manifest.json", "checks/VERIFICATION.md", "checks/verify.py"):
        assert (directory / relative).is_file(), f"{name}: missing {relative}"
    lake = tomllib.loads((lean_root / "lakefile.toml").read_text())
    manifest = json.loads((lean_root / "lake-manifest.json").read_text())
    assert lake["name"] == manifest["name"], f"{name}: project/manifest name mismatch"
    requirement = next(p for p in lake["require"] if p["name"] == "mathlib")
    resolved = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert requirement["rev"] == resolved["rev"] == resolved["inputRev"] == (
        "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    ), f"{name}: inconsistent pinned Mathlib revision"
    assert (lean_root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    configs = list((lean_root / "palomar").glob("*/comparator.json"))
    assert len(configs) == 1, f"{name}: expected one comparator configuration"
    config = json.loads(configs[0].read_text())
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    challenge = local_module(lean_root, config["challenge_module"])
    solution = local_module(lean_root, config["solution_module"])
    assert challenge and solution, f"{name}: module paths missing"
    assert configs[0].with_name("formalization.yaml").is_file()

    challenge_code = lean_code(challenge.read_text())
    solution_code = lean_code(solution.read_text())
    cs, ss = signatures(challenge_code), signatures(solution_code)
    targets = config["theorem_names"]
    assert targets and len(targets) == len(set(targets))
    for qualified in targets:
        short = qualified.rsplit(".", 1)[-1]
        namespace = qualified.rsplit(".", 1)[0]
        assert re.search(r"\bnamespace\s+" + re.escape(namespace) + r"\b", challenge_code)
        assert re.search(r"\bnamespace\s+" + re.escape(namespace) + r"\b", solution_code)
        assert short in cs and short in ss, f"{name}: absent target {qualified}"
        assert cs[short] == ss[short], f"{name}: written statement differs for {qualified}"

    files = sorted(lean_root.rglob("*.lean"))
    files = [p for p in files if ".lake" not in p.parts]
    for path in files:
        if path == challenge:
            continue
        code = lean_code(path.read_text())
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", code), f"{path}: proof hole or new axiom"
        assert not re.search(r"\b(?:unsafe|implemented_by|native_decide)\b", code), f"{path}: unchecked implementation"

    closure = challenge_closure(lean_root, challenge)
    for path in closure:
        if path != challenge:
            code = lean_code(path.read_text())
            assert not DECL.search(code), f"{name}: Challenge imports a theorem module {path}"
            assert not re.search(r"\b(?:axiom|sorry|admit)\b", code)

    # The reference format duplicates a marked definition block. Packages that
    # import canonical theorem-free definitions instead are checked above.
    begin, end = "-- BEGIN SHARED DEFINITIONS", "-- END SHARED DEFINITIONS"
    raw_challenge = challenge.read_text()
    if begin in raw_challenge:
        block = raw_challenge.split(begin, 1)[1].split(end, 1)[0]
        matches = []
        for path in files:
            if path == challenge or "palomar" in path.parts:
                continue
            raw = path.read_text()
            if begin in raw and end in raw:
                matches.append(raw.split(begin, 1)[1].split(end, 1)[0] == block)
        assert any(matches), f"{name}: copied definitions differ from canonical source"

    fingerprint = hashlib.sha256()
    for path in files:
        fingerprint.update(str(path.relative_to(directory)).encode() + b"\0")
        fingerprint.update(path.read_bytes() + b"\0")
    return {
        "package": name,
        "lean_source_files": len(files),
        "written_challenge_solution_signatures": len(targets),
        "challenge_local_import_closure": [str(p.relative_to(directory)) for p in closure],
        "lean_source_sha256": fingerprint.hexdigest(),
        "static_checks": "passed",
        "lean_compilation": "not run",
        "kernel_verification": "not run",
        "palomar_comparator": "not run",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="*", choices=PACKAGES)
    parser.add_argument("--json", type=Path, help="write a static evidence report")
    parser.add_argument("--schema", type=Path, help="validate metadata against a local v0.4 JSON schema")
    args = parser.parse_args()
    report = {"checks": [check_package(p) for p in (args.packages or PACKAGES)]}
    if args.schema:
        import jsonschema
        import yaml
        schema = json.loads(args.schema.read_text())
        for record in report["checks"]:
            metadata = list((ROOT / "drafts" / record["package"] / "lean" / "palomar").glob("*/formalization.yaml"))
            assert len(metadata) == 1
            jsonschema.Draft7Validator(schema).validate(yaml.safe_load(metadata[0].read_text()))
            record["metadata_schema"] = "v0.4: passed"
        report["schema_sha256"] = hashlib.sha256(args.schema.read_bytes()).hexdigest()
    rendered = json.dumps(report, indent=2) + "\n"
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
