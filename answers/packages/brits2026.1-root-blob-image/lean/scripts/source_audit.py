#!/usr/bin/env python3
"""Source-only scope and placeholder audit; this is not a kernel or axiom audit."""
import re
from pathlib import Path
from sync_targets import DEFS, TARGETS, outputs

ROOT = Path(__file__).resolve().parents[1]


def uncomment(src):
    out = []
    i = depth = 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = len(src) if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    assert depth == 0, "unclosed block comment"
    return "".join(out)


def main():
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")
    files = sorted((ROOT / "RootBlobImage").glob("*.lean"))
    files.append(ROOT / "palomar/RootBlobImage/Solution.lean")
    for p in files:
        assert not forbidden.search(uncomment(p.read_text())), f"forbidden proof token: {p}"
    challenge = uncomment((ROOT / "palomar/RootBlobImage/Challenge.lean").read_text())
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["RootBlobImage.Statement" + m for m in DEFS]
    expected = outputs()
    for module in DEFS:
        name = "Statement" + module + ".lean"
        src = (ROOT / "palomar/RootBlobImage" / name).read_text()
        assert src == expected[name], name
        assert not forbidden.search(uncomment(src)), name
    assert len(re.findall(r"\bsorry\b", challenge)) == len(TARGETS)
    assert len(re.findall(r"^theorem ", challenge, re.M)) == len(TARGETS)
    print(f"{len(files)} library/Solution files have no proof placeholders or custom axioms; "
          f"Challenge has {len(TARGETS)} intentional holes")


if __name__ == "__main__":
    main()
