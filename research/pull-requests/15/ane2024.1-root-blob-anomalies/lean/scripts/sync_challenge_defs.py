#!/usr/bin/env python3
"""Synchronize the standalone Palomar challenge's exact source definitions."""
from pathlib import Path
import argparse
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = [
    "RootBlob/Defs.lean",
    "RootBlob/TreeDefs.lean",
    "RootBlob/GenealogyDefs.lean",
    "RootBlob/CoalescentDefs.lean",
    "RootBlob/CoalescentClockDefs.lean",
    "RootBlob/ClockMixtureDefs.lean",
    "RootBlob/RoutingDefs.lean",
]
CHALLENGE = ROOT / "palomar/RootBlob/Challenge.lean"
BEGIN = "-- BEGIN COPIED DEFINITIONS\n"
END = "-- END COPIED DEFINITIONS\n"

def source_body(name):
    text = (ROOT / name).read_text()
    opening = re.search(r"^namespace (RootBlob(?:\.[A-Za-z_][A-Za-z_0-9]*)*)[ \t]*$", text, re.M)
    if opening is None:
        raise ValueError(f"{name}: missing RootBlob namespace")
    namespace = opening.group(1)
    endings = list(re.finditer(rf"^end {re.escape(namespace)}[ \t]*$", text, re.M))
    if not endings or endings[-1].start() <= opening.start():
        raise ValueError(f"{name}: missing matching namespace end")
    body = text[opening.start():endings[-1].end()] + "\n"
    if re.search(r"^\s*(?:theorem|lemma|axiom)\s", body, re.M):
        raise ValueError(f"{name}: shared definitions must contain no theorem, lemma or axiom declarations")
    if re.search(r"\bsorry\b", body):
        raise ValueError(f"{name}: shared definitions contain an admission")
    return f"-- Exact definitions from {name}\n" + body

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    shared = BEGIN + "\n".join(source_body(name) for name in SOURCES) + END
    text = CHALLENGE.read_text()
    start = text.index(BEGIN)
    stop = text.index(END) + len(END)
    if args.check:
        if text[start:stop] != shared:
            sys.exit("Challenge definitions differ; run python3 scripts/sync_challenge_defs.py")
        print(f"Challenge definitions exactly match all {len(SOURCES)} pure definition modules.")
    else:
        CHALLENGE.write_text(text[:start] + shared + text[stop:])
        print("Synchronized standalone Challenge definitions.")

if __name__ == "__main__":
    main()
