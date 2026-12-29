#!/usr/bin/env python3
"""Static source audit. This does not substitute for Lean/Comparator verification."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text[i:i+2] == "--":
            j = text.find("\n", i)
            i = len(text) if j == -1 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(out)


def signatures(text):
    text = strip_comments(text)
    return {m.group(1): " ".join(m.group(2).split())
            for m in re.finditer(r"(?m)^theorem (\w+)([\s\S]*?) := by", text)}


def shared(text):
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    assert text.count(begin) == text.count(end) == 1
    return text[text.index(begin):text.index(end)+len(end)]


def main():
    dest = ROOT/"palomar/ReversibleTriples"
    challenge = (dest/"Challenge.lean").read_text()
    solution = (dest/"Solution.lean").read_text()
    defs = (ROOT/"ReversibleTriples/Defs.lean").read_text()
    assert shared(challenge) == shared(defs), "Challenge definitions differ"
    imports = re.findall(r"(?m)^public import (\S+)$", challenge)
    assert imports == re.findall(r"(?m)^public import (\S+)$", defs)
    assert imports and all(module.startswith("Mathlib.") for module in imports)
    assert "import ReversibleTriples" not in challenge
    cs, ss = signatures(challenge), signatures(solution)
    assert cs == ss, "Challenge/Solution signatures differ"
    config = json.loads((dest/"comparator.json").read_text())
    names = {x.rsplit(".", 1)[1] for x in config["theorem_names"]}
    assert set(cs) == names, "Comparator target mismatch"
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(names)
    library = list((ROOT/"ReversibleTriples").glob("*.lean"))
    libsignatures = {}
    for p in library:
        content = strip_comments(p.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", content), p
        libsignatures.update(signatures(content))
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", strip_comments(solution))
    assert all(cs[name] == libsignatures[name] for name in names), "Library statement mismatch"
    mapping = json.loads((ROOT.parent/"theorem-map.json").read_text())
    assert {x["target"] for x in mapping} == set(config["theorem_names"])
    pin = (ROOT/"lean-toolchain").read_text().strip()
    assert pin == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((ROOT/"lake-manifest.json").read_text())
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    report = dict(status="passed", kind="static_source_checks_only", targets=len(names),
                  library_modules=len(library), library_theorems=len(libsignatures),
                  library_admissions=0, solution_admissions=0,
                  deliberate_challenge_holes=len(names),
                  shared_definitions_sha256=hashlib.sha256(shared(defs).encode()).hexdigest())
    (ROOT.parent/"checks/source-results.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
