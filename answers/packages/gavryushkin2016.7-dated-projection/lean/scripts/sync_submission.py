#!/usr/bin/env python3
"""Generate or verify independent Palomar snapshots."""
from pathlib import Path
import argparse, json, re
ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Heights', 'Selection', 'Projection', 'Geometry']

def expected():
    cfg = json.loads((ROOT / "palomar/DatedProjection/comparator.json").read_text())
    targets = [x.removeprefix("DatedProjectionChallenge.") for x in cfg["theorem_names"]]
    sources = {m: (ROOT / "DatedProjection" / (m + ".lean")).read_text() for m in MODULES}
    headers = {}
    for source in sources.values():
        for match in re.finditer(r"^theorem\s+(\w+)\b.*?:=\s*by", source, re.M | re.S):
            name = match.group(1)
            assert name not in headers, name
            headers[name] = match.group(0)
    prefix = "/- Source definitions and interfaces come from the canonical modules. -/\n"
    challenge = prefix + sources["Defs"].replace("DatedProjection", "DatedProjectionChallenge")
    challenge += "\nopen scoped BigOperators\n\nnamespace DatedProjectionChallenge\n\n"
    for name in targets:
        challenge += headers[name] + "\n  sorry\n\n"
    challenge += "end DatedProjectionChallenge\n"
    solution = prefix + "import Mathlib\n\n"
    for name in MODULES:
        source = re.sub(r"^import .*\n", "", sources[name], flags=re.M)
        solution += "\n/- Replay of canonical " + name + ".lean. -/\n"
        solution += source.replace("DatedProjection", "DatedProjectionChallenge") + "\n"
    return {"Challenge.lean": challenge, "Solution.lean": solution}, len(targets)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    snapshots, count = expected()
    for name, body in snapshots.items():
        path = ROOT / "palomar/DatedProjection" / name
        if args.check:
            assert path.read_text() == body, "stale snapshot: " + name
        else:
            path.write_text(body)
    print(f"{count} theorem interfaces and shared definitions " + ("PASS" if args.check else "generated"))

if __name__ == "__main__": main()
