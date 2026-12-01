#!/usr/bin/env python3
"""Source correspondence checks. This is not Lean elaboration or kernel checking."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/StiefelRegression"


def clean(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and s.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif s.startswith("--", i):
            end = s.find("\n", i)
            i = len(s) if end < 0 else end
        else:
            out.append(s[i])
            i += 1
    assert depth == 0
    return "".join(out)


def signatures(s):
    s = clean(s)
    ans = {}
    for m in re.finditer(r"^theorem\s+([\w]+)\b", s, re.M):
        body = re.search(r":=\s*by\b", s[m.end():])
        assert body, m.group(1)
        ans[m.group(1)] = re.sub(r"\s+", " ", s[m.end():m.end() + body.start()]).strip()
    return ans


def main():
    definitions = (LEAN / "StiefelRegression/Defs.lean").read_text()
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    assert challenge.startswith(definitions + "\n")
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    library = "\n".join(p.read_text() for p in (LEAN / "StiefelRegression").glob("*.lean"))
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", clean(library + solution))
    cfg = json.loads((PAL / "comparator.json").read_text())
    sigs = [signatures(s) for s in (library, challenge, solution)]
    for name in cfg["theorem_names"]:
        short = name.rsplit(".", 1)[-1]
        assert len({s[short] for s in sigs}) == 1, short
    expected = len(cfg["theorem_names"])
    assert len(re.findall(r"\bsorry\b", clean(challenge))) == expected
    print(json.dumps({"targets": expected, "definitions": "identical library/Challenge",
                      "signatures": "identical library/Challenge/Solution",
                      "library_solution_holes": 0,
                      "lean_compilation_by_this_check": "not performed (static check)",
                      "scope": "static source correspondence only"}, indent=2))


if __name__ == "__main__":
    main()
