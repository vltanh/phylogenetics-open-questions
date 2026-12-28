"""Generate comparator statements and audit references from BlobReconstruction.Main."""

import argparse
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="Fail on an out-of-date interface.")
options = parser.parse_args()


def emit(path, content):
    if options.check:
        if path.read_text() != content:
            raise SystemExit(f"Interface mismatch in {path}")
    else:
        path.write_text(content)


root = Path(__file__).resolve().parents[1] / "lean"
palomar = root / "palomar/BlobReconstruction"
text = (root / "BlobReconstruction/Main.lean").read_text()
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end BlobReconstruction)",
                     re.M | re.S)
targets = [m[2] for m in pattern.finditer(text)]
tick = chr(96)
labels = re.findall(r"^/-- " + tick + r"(\S+?)" + tick + " ", text, re.M)
assert len(labels) == len(targets)

def binders(signature):
    rest = signature.strip()
    explicit = []
    while rest[0] in '({[':
        first = rest[0]
        last = {'(': ')', '{': '}', '[': ']'}[first]
        depth = 1
        for i in range(1, len(rest)):
            depth += (rest[i] == first) - (rest[i] == last)
            if depth == 0:
                break
        if first == '(':
            explicit.extend(rest[1:i].split(':', 1)[0].strip().split())
        rest = rest[i + 1:].strip()
    assert rest.startswith(':'), rest
    return ' '.join(explicit)

for target, imported in (("Challenge", "Inputs"), ("Solution", "Main")):
    def body(match):
        name = match[2]
        args = binders(match[1].removeprefix("theorem " + name))
        proof = "sorry" if target == "Challenge" else (
            f"exact BlobReconstructionResults.{name} {args}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text)
    result = re.sub(r"(^public import .*\n)+", f"public import BlobReconstruction.{imported}\n",
                    result, flags=re.M)
    result = result.replace("namespace BlobReconstructionResults", "namespace BlobReconstruction")
    result = result.replace("end BlobReconstructionResults", "end BlobReconstruction")
    emit(palomar / f"{target}.lean", result)

config = palomar / "comparator.json"
spec = json.loads(config.read_text())
spec["theorem_names"] = ["BlobReconstruction." + k for k in targets]
emit(config, json.dumps(spec, ensure_ascii=False, indent=2) + "\n")

audit = root / "scripts/Audit.lean"
content = audit.read_text()
modules = sorted("BlobReconstruction." + p.stem for p in (root / "BlobReconstruction").glob("*.lean"))
edits = [
    (r"(^import all .*\n)+", "".join(f"import all {m}\n" for m in modules + ["BlobReconstruction", "BlobReconstruction.Solution"])),
    (r"(?<=meta def paperResults : List \(String × Name\) :=\n)  \[[^\]]*\]",
     "  [" + ",\n   ".join(f'("{label}", {tick*2}BlobReconstructionResults.{name})'
                             for label, name in zip(labels, targets)) + "]"),
    (r"(?<=meta def solutionResults : List Name :=\n)  \[[^\]]*\]",
     "  [" + ",\n   ".join(tick*2 + n for n in spec["theorem_names"]) + "]"),
]
for pat, replacement in edits:
    content, count = re.subn(pat, replacement, content, flags=re.M)
    assert count == 1
emit(audit, content)
