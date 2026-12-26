#!/usr/bin/env python3
"""Static draft checks only: this script does not invoke or replace Lean's kernel."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def no_comments(text):
    # The submitted sources have no nested block comments or comment delimiters in strings.
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


MODIFIERS = r"(?:(?:private|protected|public|noncomputable|unsafe|partial|meta)[ \t]+)*"
THEOREM_START = re.compile(
    r"^[ \t]*" + MODIFIERS + r"(?P<kind>theorem|lemma)[ \t]+(?P<name>[\w'.]+)\b",
    re.M,
)
DECLARATION_START = re.compile(
    r"^[ \t]*" + MODIFIERS +
    r"(?:theorem|lemma|def|abbrev|instance|axiom|opaque|constant|inductive|structure|class|example)\b",
    re.M,
)


def signatures_text(raw, label):
    """Read each header to its first :=, independently of the proof term's form.

    These source headers contain no let/default-value assignments. A declaration
    before the assignment is an error, never part of a previous header. This is
    a deliberately restricted source parser, not a Lean elaborator.
    """
    text = no_comments(raw)
    result = {}
    for declaration in THEOREM_START.finditer(text):
        name = declaration.group("name")
        assert name not in result, f"Duplicate theorem declaration {name}: {label}"
        assignment = text.find(":=", declaration.end())
        assert assignment >= 0, f"Missing := for {name}: {label}"
        next_declaration = DECLARATION_START.search(text, declaration.end())
        assert next_declaration is None or next_declaration.start() > assignment, (
            f"Header of {name} swallowed another declaration: {label}"
        )
        header = text[declaration.start("kind"):assignment]
        result[name] = " ".join(header.split())
    return result


def signatures(path):
    return signatures_text(path.read_text(), str(path))


def target_declarations_only(text, label):
    """Challenge/Solution target sections may not silently add new assumptions."""
    stripped = no_comments(text)
    for declaration in DECLARATION_START.finditer(stripped):
        assert THEOREM_START.match(stripped, declaration.start()), (
            f"Unexpected non-theorem declaration in {label}: {declaration.group(0).strip()}"
        )


def main():
    challenge = LEAN / "palomar/PAMTraps/Challenge.lean"
    solution = LEAN / "palomar/PAMTraps/Solution.lean"
    expected = json.loads((LEAN / "palomar/PAMTraps/comparator.json").read_text())
    c, s = signatures(challenge), signatures(solution)
    targets = expected["theorem_names"]
    prefix = "PAMTrapsChallenge."
    assert len(targets) == len(set(targets)), "Duplicate comparator target"
    assert all(name.startswith(prefix) for name in targets), "Wrong comparator namespace"
    names = [name[len(prefix):] for name in targets]
    assert list(c) == names, "Challenge theorem count/order differs from comparator"
    assert list(s) == names, "Solution theorem count/order differs from comparator"
    assert c == s, "Challenge/Solution theorem signatures differ"
    library = {}
    for path in sorted((LEAN / "PAMTraps").glob("*.lean")):
        for name, signature in signatures(path).items():
            assert name not in library, f"Duplicate library theorem {name}: {path}"
            library[name] = signature
    for name in names:
        assert name in library, f"Exported theorem missing from proof library: {name}"
        assert c[name] == library[name], f"Export/library signature mismatch: {name}"
    assert challenge.read_text().startswith("import Mathlib\n")
    assert re.findall(r"^import[ \t]+(.+)$", challenge.read_text(), re.M) == ["Mathlib"]
    assert solution.read_text().startswith("import PAMTraps.Main\n")
    assert "Challenge" not in no_comments(solution.read_text()).split("namespace")[0]
    for path in LEAN.rglob("*.lean"):
        if path == challenge:
            continue
        stripped = no_comments(path.read_text())
        forbidden = re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", stripped)
        assert not forbidden, (str(path), forbidden.group(0) if forbidden else "")
    definitions = LEAN / "PAMTraps/Defs.lean"
    def shared(text):
        assert text.count("-- BEGIN SHARED DEFINITIONS\n") == 1
        assert text.count("-- END SHARED DEFINITIONS") == 1
        return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
    assert shared(challenge.read_text()) == shared(definitions.read_text()), "Challenge definitions drifted"
    target_declarations_only(challenge.read_text().split("-- END SHARED DEFINITIONS", 1)[1], "Challenge")
    target_declarations_only(solution.read_text(), "Solution")
    assert not re.search(r"^\s*(theorem|axiom)\s", no_comments(definitions.read_text()), re.M)
    assert len(re.findall(r"\bsorry\b", no_comments(challenge.read_text()))) == len(c)
    result = {
        "source_status": "passed",
        "kernel_compilation": "not run",
        "comparator_and_nanoda": "not run",
        "matching_theorem_signatures": len(c),
        "library_signature_matches": len(names),
        "target_count_and_order": "match comparator",
        "standalone_challenge_definitions": "literal match",
        "solution_placeholders_or_extra_axioms": 0,
        "shared_definitions_sha256": hashlib.sha256(definitions.read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
