"""Generate comparator statements and audit references from FixedTaxonLikelihood.Main."""

import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/FixedTaxonLikelihood"
text = (root / "FixedTaxonLikelihood/Main.lean").read_text()
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end FixedTaxonLikelihoodResult)",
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

for target, imported in (("Challenge", "TargetDefs"), ("Solution", "Main")):
    def body(match):
        name = match[2]
        args = binders(match[1].removeprefix("theorem " + name))
        proof = "sorry" if target == "Challenge" else (
            f"exact FixedTaxonLikelihoodResult.{name} {args}".rstrip())
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text)
    result = re.sub(r"(^public import .*\n)+", f"public import FixedTaxonLikelihood.{imported}\n",
                    result, flags=re.M)
    result = result.replace("namespace FixedTaxonLikelihoodResult", "namespace FixedTaxonLikelihoodChallenge")
    result = result.replace("end FixedTaxonLikelihoodResult", "end FixedTaxonLikelihoodChallenge")
    (palomar / f"{target}.lean").write_text(result)

config = palomar / "comparator.json"
spec = json.loads(config.read_text())
spec["theorem_names"] = ["FixedTaxonLikelihoodChallenge." + k for k in targets]
config.write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n")

audit = root / "scripts/Audit.lean"
content = audit.read_text()
modules = sorted("FixedTaxonLikelihood." + p.stem for p in (root / "FixedTaxonLikelihood").glob("*.lean"))
edits = [
    (r"(^import all .*\n)+", "".join(f"import all {m}\n" for m in modules + ["FixedTaxonLikelihood", "FixedTaxonLikelihood.Solution"])),
    (r"(?<=meta def paperResults : List \(String × Name\) :=\n)  \[[^\]]*\]",
     "  [" + ",\n   ".join(f'("{label}", {tick*2}FixedTaxonLikelihoodProof.{name})'
                             for label, name in zip(labels, targets)) + "]"),
    (r"(?<=meta def solutionResults : List Name :=\n)  \[[^\]]*\]",
     "  [" + ",\n   ".join(tick*2 + n for n in spec["theorem_names"]) + "]"),
]
for pat, replacement in edits:
    content, count = re.subn(pat, replacement, content, flags=re.M)
    assert count == 1
audit.write_text(content)
