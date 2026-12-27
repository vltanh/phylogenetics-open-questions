#!/usr/bin/env python3
"""Static checks for a source-reviewed Lean/Palomar research package.

This does not elaborate Lean, audit kernel axioms, or run Comparator. It checks
admission tokens, local Challenge import boundaries, exact theorem signatures,
and (optionally) the official formalization.yaml JSON schema.
"""

import argparse
import json
from pathlib import Path
import re


def without_comments(text):
    """Remove nested Lean comments while preserving strings and line breaks."""
    out = []
    index = 0
    depth = 0
    in_string = False
    while index < len(text):
        pair = text[index:index + 2]
        char = text[index]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                index += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                index += 2
            else:
                out.append("\n" if char == "\n" else " ")
                index += 1
        elif in_string:
            out.append(char)
            index += 1
            if char == "\\" and index < len(text):
                out.append(text[index])
                index += 1
            elif char == '"':
                in_string = False
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            index += 2
        elif pair == "--":
            end = text.find("\n", index)
            if end < 0:
                end = len(text)
            out.extend(" " * (end - index))
            index = end
        else:
            out.append(char)
            in_string = char == '"'
            index += 1
    if depth or in_string:
        raise ValueError("unterminated Lean comment or string")
    return "".join(out)


def signatures(text):
    """Read ordinary theorem headers, stopping at their proof assignment."""
    result = {}
    code = without_comments(text)
    pattern = r"\b(?:theorem|lemma)\s+([\w'.]+)\s*"
    for match in re.finditer(pattern, code):
        start = match.end()
        depth = 0
        index = start
        in_string = False
        while index < len(code):
            char = code[index]
            if in_string:
                if char == "\\":
                    index += 2
                    continue
                if char == '"':
                    in_string = False
            elif char == '"':
                in_string = True
            elif char in "({[":
                depth += 1
            elif char in ")}]":
                depth -= 1
            elif code[index:index + 2] == ":=" and depth == 0:
                break
            index += 1
        if index == len(code):
            raise ValueError(f"no proof assignment for {match.group(1)}")
        name = match.group(1)
        if name in result:
            raise ValueError(f"duplicate local theorem name {name}")
        result[name] = " ".join(code[start:index].split())
    return result


def resolve_module(lean, module):
    relative = Path(*module.split(".")).with_suffix(".lean")
    for base in (lean, lean / "palomar"):
        path = base / relative
        if path.is_file():
            return path
    return None


def declaration_namespaces(text):
    """Track namespaces at theorem declarations, ignoring definition-only scopes."""
    code = without_comments(text)
    event = re.compile(
        r"^\s*(namespace|section|end)\b[^\n]*|\b(?:theorem|lemma)\s+([\w'.]+)", re.M)
    scopes = []
    names = {}
    for match in event.finditer(code):
        kind = match.group(1)
        if kind in ("namespace", "section"):
            tokens = match.group(0).split()
            scopes.append((kind, tokens[1] if len(tokens) > 1 else ""))
        elif kind == "end":
            if not scopes:
                raise ValueError("unmatched end in namespace scan")
            scopes.pop()
        else:
            short = match.group(2)
            prefix = [name for scope, name in scopes if scope == "namespace"]
            names[short] = ".".join(prefix + [short])
    return names


def check_pure_imports(lean, challenge):
    seen = set()

    def visit(path, is_challenge=False):
        if path in seen:
            return
        seen.add(path)
        code = without_comments(path.read_text())
        if not is_challenge and re.search(r"\b(?:theorem|lemma|example)\b", code):
            raise ValueError(f"Challenge imports a local proof module: {path}")
        for imports in re.findall(r"^\s*import\s+([^\n]+)", code, re.M):
            for module in imports.split():
                dependency = resolve_module(lean, module)
                if dependency is not None:
                    visit(dependency)
                elif not (module == "Mathlib" or module.startswith("Mathlib.")
                          or module == "Std" or module.startswith("Std.")):
                    raise ValueError(f"unresolved Challenge import: {module}")

    visit(challenge, is_challenge=True)
    return [str(path.relative_to(lean)) for path in sorted(seen)]


def audit(directory, schema=None):
    directory = directory.resolve()
    lean = directory / "lean"
    configs = list((lean / "palomar").glob("*/comparator.json"))
    if len(configs) != 1:
        raise ValueError(f"expected one Comparator configuration: {directory}")
    config_path = configs[0]
    config = json.loads(config_path.read_text())
    challenge = resolve_module(lean, config["challenge_module"])
    solution = resolve_module(lean, config["solution_module"])
    if challenge is None or solution is None:
        raise ValueError("missing Challenge or Solution module")
    challenge_headers = signatures(challenge.read_text())
    solution_headers = signatures(solution.read_text())
    challenge_names = declaration_namespaces(challenge.read_text())
    solution_names = declaration_namespaces(solution.read_text())
    targets = config["theorem_names"]
    for target in targets:
        short = target.split(".")[-1]
        if short not in challenge_headers or short not in solution_headers:
            raise ValueError(f"missing target {target}")
        if challenge_headers[short] != solution_headers[short]:
            raise ValueError(f"different Challenge/Solution signatures: {target}")
        if challenge_names[short] != target or solution_names[short] != target:
            raise ValueError(f"different Challenge/Solution namespaces: {target}")
    if set(challenge_headers) != {target.split(".")[-1] for target in targets}:
        raise ValueError("Challenge declarations and Comparator targets differ")
    pure_imports = check_pure_imports(lean, challenge)
    modules = [p for p in lean.rglob("*.lean") if ".lake" not in p.parts]
    for path in modules:
        code = without_comments(path.read_text())
        forbidden = r"\b(?:admit|sorryAx|axiom|native_decide|unsafe)\b"
        if path != challenge:
            forbidden = r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe)\b"
        if re.search(forbidden, code):
            raise ValueError(f"admission or unsafe proof token: {path}")
    challenge_holes = len(re.findall(r"\bsorry\b", without_comments(challenge.read_text())))
    if challenge_holes != len(targets):
        raise ValueError("Challenge must have exactly one intentional hole per target")
    schema_status = "not requested"
    if schema is not None:
        import jsonschema
        import yaml
        metadata = yaml.safe_load((config_path.parent / "formalization.yaml").read_text())
        jsonschema.Draft7Validator(schema).validate(metadata)
        schema_status = "passed"
    return {"package": directory.name, "lean_modules": len(modules),
            "palomar_targets": len(targets), "exact_signatures": "passed",
            "proof_admission_scan": "passed", "challenge_imports": pure_imports,
            "metadata_schema": schema_status, "lean_compiled": False,
            "kernel_axioms_audited": False, "comparator_executed": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", type=Path, nargs="*",
                        default=[Path(__file__).resolve().parents[2]])
    parser.add_argument("--schema", type=Path,
                        help="Local official v0.4.schema.json (no network requests)")
    args = parser.parse_args()
    schema = json.loads(args.schema.read_text()) if args.schema else None
    print(json.dumps([audit(path, schema) for path in args.directories], indent=2))


if __name__ == "__main__":
    main()
