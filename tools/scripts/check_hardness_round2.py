#!/usr/bin/env python3
"""Source/package checks for the three hardness-round-two drafts.

This does not invoke Lean, elaborate a term, or run Comparator.  In particular,
a successful result is not a proof-verification or axiom-audit receipt.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[2]
PACKAGES = (
    "kececioglu1993.5-trace-cut",
    "chang2013.1-maximization-hardness",
    "docker2019.1-common-level-one-trees",
)
PACKAGE_PATHS = {
    "kececioglu1993.5-trace-cut": "kececioglu1993.5-greedy-trace-obstruction/variants/kececioglu1993.5-trace-cut",
}


def package_directory(name: str) -> Path:
    return ROOT / "drafts" / PACKAGE_PATHS.get(name, name)


def uncomment(text: str) -> str:
    """Remove nested Lean block comments and line comments, preserving strings."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < len(text):
                out.append(text[i + 1])
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                i += 1
        elif pair == "/-":
            out.append(" ")
            depth = 1
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            quoted = text[i] == '"'
            out.append(text[i])
            i += 1
    assert depth == 0, "unterminated Lean comment"
    return "".join(out)


def signatures(text: str) -> dict[str, str]:
    """Read theorem headers up to a depth-zero :=; not a Lean parser."""
    text = uncomment(text)
    result = {}
    for match in re.finditer(r"(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+(\w+)\b", text):
        i, depth, quoted = match.end(), 0, False
        start = i
        while i < len(text):
            char = text[i]
            if quoted:
                if char == "\\":
                    i += 2
                    continue
                if char == '"':
                    quoted = False
            elif char == '"':
                quoted = True
            elif char in "([{":
                depth += 1
            elif char in ")]}":
                depth -= 1
            elif depth == 0 and text[i:i + 2] == ":=":
                break
            i += 1
        assert i < len(text), f"no proof assignment for {match.group(1)}"
        name = match.group(1)
        assert name not in result, f"duplicate local theorem name: {name}"
        result[name] = " ".join(text[start:i].split())
    return result


def module_path(project: Path, module: str) -> Path:
    rel = Path(*module.split(".")).with_suffix(".lean")
    for base in (project, project / "palomar"):
        if (base / rel).is_file():
            return base / rel
    raise AssertionError(f"missing local module {module} in {project}")


def independent_imports(project: Path, challenge: Path) -> None:
    seen = set()

    def visit(path: Path, is_root: bool = False) -> None:
        if path in seen:
            return
        seen.add(path)
        text = uncomment(path.read_text())
        if not is_root:
            assert not re.search(r"\b(theorem|lemma|axiom|sorry|admit)\b", text), (
                f"Challenge imports proofs or holes through {path.relative_to(ROOT)}"
            )
        for line in re.findall(r"(?m)^\s*import\s+([^\n]+)", text):
            for module in line.split():
                if module.split(".")[0] not in {"Mathlib", "Init", "Lean", "Std"}:
                    visit(module_path(project, module))

    visit(challenge, True)


def check_archive(package: Path) -> None:
    archive = package / "submission.zip"
    manifest = json.loads((package / "PACKAGE_MANIFEST.json").read_text())
    expected = {f"{package.name}/{name}" for name in manifest["sha256"]}
    expected.add(f"{package.name}/PACKAGE_MANIFEST.json")
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None, f"corrupt archive {archive}"
        assert set(z.namelist()) == expected, f"archive member set mismatch: {archive}"
        for member in z.namelist():
            if member.endswith("/"):
                continue
            relative = Path(member)
            assert relative.parts[0] == package.name
            local = package.joinpath(*relative.parts[1:])
            assert local.is_file(), f"archive has absent file {member}"
            assert z.read(member) == local.read_bytes(), f"stale archive file {member}"
    for rel, digest in manifest["sha256"].items():
        actual = hashlib.sha256((package / rel).read_bytes()).hexdigest()
        assert digest == actual, f"manifest mismatch {package.name}/{rel}"


def check_package(name: str, schema: Path | None, archives: bool) -> dict:
    package = package_directory(name)
    for relative in ("README.md", "docs/paper.tex", "docs/paper.pdf", "lean/lakefile.toml", "lean/lean-toolchain"):
        assert (package / relative).is_file(), f"missing {name}/{relative}"
    project = package / "lean"
    configs = list((project / "palomar").rglob("comparator.json"))
    assert len(configs) == 1, f"expected one Comparator configuration in {name}"
    config_path = configs[0]
    config = json.loads(config_path.read_text())
    challenge = module_path(project, config["challenge_module"])
    solution = module_path(project, config["solution_module"])
    independent_imports(project, challenge)
    statements, proofs = signatures(challenge.read_text()), signatures(solution.read_text())
    targets = [x.rsplit(".", 1)[-1] for x in config["theorem_names"]]
    assert len(targets) == len(set(targets)), f"duplicate target in {name}"
    assert set(targets) == set(statements) == set(proofs), f"target set mismatch in {name}"
    for target in targets:
        assert statements[target] == proofs[target], f"statement mismatch: {name}/{target}"
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")
    proof_files = 0
    for path in project.rglob("*.lean"):
        if ".lake" in path.parts or path == challenge:
            continue
        text = uncomment(path.read_text())
        assert not forbidden.search(text), f"forbidden proof token in {path.relative_to(ROOT)}"
        proof_files += 1
    permitted = set(config.get("permitted_axioms", []))
    assert permitted <= {"propext", "Quot.sound", "Classical.choice"}
    assert config.get("enable_nanoda") is True
    metadata = config_path.parent / "formalization.yaml"
    assert metadata.is_file()
    if schema:
        import jsonschema
        import yaml
        data = yaml.safe_load(metadata.read_text())
        jsonschema.Draft7Validator(json.loads(schema.read_text())).validate(data)
    if archives:
        check_archive(package)
    return {"package": name, "targets": len(targets), "source_files_scanned": proof_files,
            "statement_texts_match": True, "challenge_imports_theorem_free": True,
            "scope": "static checks"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="local official v0.4 metadata schema")
    parser.add_argument("--archives", action="store_true", help="check final archives and hashes")
    args = parser.parse_args()
    reports = [check_package(name, args.schema, args.archives) for name in PACKAGES]
    print(json.dumps({"check_kind": "static-source-and-package-checks", "reports": reports}, indent=2))
