#!/usr/bin/env python3
"""Synchronize independent public targets; --check performs source review checks.

This is a textual check only. It never invokes Lean and does not establish
elaboration, kernel checking or semantic equality of different statements.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
MODULES = ["Model", "Inverse", "Topology", "Likelihood", "Testing"]


def arguments(header, name):
    prefix = header[len("theorem " + name):]
    groups, stack, start = [], [], None
    for i, ch in enumerate(prefix):
        if ch in "({[":
            if not stack:
                start = i + 1
            stack.append(ch)
        elif ch in ")}]":
            stack.pop()
            if not stack:
                groups.append(prefix[start:i])
        elif ch == ":" and not stack:
            break
    result = []
    for group in groups:
        names = group.split(":", 1)[0].strip().split()
        for arg in names:
            assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", arg), (name, arg)
        result.extend(names)
    return result


def inventory():
    result = []
    for module in MODULES:
        text = (LEAN / "CollapsedTopology" / f"{module}.lean").read_text()
        for match in re.finditer(r"^(theorem\s+([A-Za-z_][A-Za-z_0-9']*)[\s\S]*?)\s*:=\s*by\b", text, re.M):
            header, name = match.group(1).rstrip(), match.group(2)
            result.append({"name": name, "module": f"CollapsedTopology.{module}",
                           "header": header, "arguments": arguments(header, name),
                           "statement_sha256": hashlib.sha256(header.encode()).hexdigest()})
    assert len({r["name"] for r in result}) == len(result)
    return result


def output_files(rows):
    start = "\nnamespace CollapsedTopologyChallenge\n\nopen CollapsedTopology\n\n"
    end = "\nend CollapsedTopologyChallenge\n"
    challenge = "import CollapsedTopology.Defs\n" + start
    solution = "import CollapsedTopology.Main\n" + start
    for row in rows:
        challenge += row["header"] + " := by\n  sorry\n\n"
        args = " ".join(row["arguments"])
        solution += row["header"] + f" := by\n  exact @CollapsedTopology.{row['name']}" + (" " + args if args else "") + "\n\n"
    challenge += end
    solution += end
    config = {"challenge_module": "CollapsedTopology.Challenge",
              "solution_module": "CollapsedTopology.Solution",
              "theorem_names": ["CollapsedTopologyChallenge." + r["name"] for r in rows],
              "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    audit = "import CollapsedTopology.Main\n\n-- Future kernel axiom audit; not executed during draft preparation.\n\n"
    audit += "\n".join("#print axioms CollapsedTopology." + r["name"] for r in rows) + "\n"
    public = [{k: v for k, v in row.items() if k != "header"} for row in rows]
    dest = LEAN / "palomar" / "CollapsedTopology"
    return {dest / "Challenge.lean": challenge, dest / "Solution.lean": solution,
            dest / "comparator.json": json.dumps(config, indent=2) + "\n",
            dest / "targets.json": json.dumps(public, indent=2) + "\n",
            LEAN / "scripts" / "Audit.lean": audit}


def strip_comments(text):
    text = re.sub(r"/\*[\s\S]*?\*/", "", text)
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows = inventory()
    outputs = output_files(rows)
    for path, expected in outputs.items():
        if args.check:
            assert path.read_text() == expected, f"Unsynchronized: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    defs = strip_comments((LEAN / "CollapsedTopology" / "Defs.lean").read_text())
    assert not re.search(r"\b(theorem|lemma|sorry|admit|axiom|native_decide)\b", defs)
    proof_paths = list((LEAN / "CollapsedTopology").glob("*.lean")) + [LEAN / "palomar/CollapsedTopology/Solution.lean"]
    for path in proof_paths:
        text = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), path
    challenge = (LEAN / "palomar/CollapsedTopology/Challenge.lean").read_text()
    imports = re.findall(r"^import (.+)$", challenge, re.M)
    assert imports == ["CollapsedTopology.Defs"]
    assert len(re.findall(r"\bsorry\b", challenge)) == len(rows)
    print(json.dumps({"public_targets": len(rows), "matching_headers": len(rows),
                      "proof_placeholders": 0, "challenge_holes": len(rows),
                      "challenge_import": imports[0], "Lean_invoked": False}, indent=2))


if __name__ == "__main__":
    main()
