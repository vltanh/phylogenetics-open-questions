#!/usr/bin/env python3
"""Copy or check both minimal definition blocks; never imports proof modules."""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[1]
CHALLENGE = ROOT / "palomar/QuintetAmalgamation/Challenge.lean"
BLOCKS = [
    ("QuintetAmalgamation/Defs.lean", "SHARED DEFINITIONS"),
    ("QuintetAmalgamation/QuartetDefs.lean", "SHARED QUARTET DEFINITIONS"),
]


def span(text, marker):
    begin, end = f"-- BEGIN {marker}", f"-- END {marker}"
    assert text.count(begin) == text.count(end) == 1, marker
    a = text.index(begin)
    b = text.index(end, a) + len(end)
    return a, b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = CHALLENGE.read_text()
    for filename, marker in BLOCKS:
        source = (ROOT / filename).read_text()
        a, b = span(source, marker)
        c, d = span(text, marker)
        if args.check:
            assert source[a:b] == text[c:d], f"Stale Challenge block: {filename}"
        else:
            text = text[:c] + source[a:b] + text[d:]
    if not args.check:
        CHALLENGE.write_text(text)
    print("PASS: both definition blocks match" if args.check else "Copied both definition blocks")


if __name__ == "__main__":
    main()
