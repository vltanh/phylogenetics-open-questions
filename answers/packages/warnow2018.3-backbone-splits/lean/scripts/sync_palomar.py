"""Match proof statements, theorem names and audit routes to the library."""

import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
text = (root / "BackboneSplits/Main.lean").read_text()
palomar = root / "palomar/BackboneSplits"
proof_args = {
    "candidates_eq_union": "hB hA s",
    "candidates_exact": "hB hA hconnected hT",
    "enumeration_exact": "hB hA",
    "output_count": "hB hA",
    "output_bounds": "hB hA",
    "width_bound": "hB hA hconnected hw",
    "simultaneous_hull": "hB hA F hF",
    "feasible_inside_hull": "hB hA hT hX hx hf",
    "disconnected_obstruction": "hB hA hx hdisc",
    "projection_connected": "hB hS hcard hx hb hd",
    "placement_intersection": "I F hh",
    "fixed_edge_lower": "hB hA he hfixed",
    "dominates": "u v a b L hs _ha hb",
    "padded_coverage": "hx hD h4 hS hc",
    "padded_optimal": "hx ha hD h4 hQ hR hT hbest",
    "restriction_binary": "hT hC hb hcard",
    "screened_exact": "hB hA hconnected hp hT",
    "dynamic_feasible": "V a X",
    "pruning_exact": "V a X s",
    "marking_exact": "V a X s",
    "screened_union": "hB hA hconnected hp s",
    "profile_connected": "hB P hx",
    "profile_union": "hp hmem s",
    "profile_bound": "hp hmem hw",
    "omissions_bound": "hp hmem",
}
pattern = re.compile(r"(^theorem (\w+).*? := by\n).*?(?=^/--|^end BackboneSplitsProof)",
                     re.M | re.S)
assert [m[2] for m in pattern.finditer(text)] == list(proof_args)
labels = re.findall(chr(96) + r"(\S+?)" + chr(96) + r"\),", text)
assert len(labels) == len(proof_args)
for target, imported in (("Challenge", "ProfileDefs"), ("Solution", "Main")):
    def body(match):
        proof = ("sorry" if target == "Challenge" else
                 f"exact BackboneSplitsProof.{match[2]} {proof_args[match[2]]}")
        return match[1] + "  " + proof + "\n\n"

    result = pattern.sub(body, text)
    result = re.sub(r"(^public import .*\n)+", f"public import BackboneSplits.{imported}\n",
                    result, flags=re.M)
    result = result.replace("namespace BackboneSplitsProof", "namespace BackboneSplitsChallenge")
    result = result.replace("end BackboneSplitsProof", "end BackboneSplitsChallenge")
    (palomar / f"{target}.lean").write_text(result)

config = palomar / "comparator.json"
spec = json.loads(config.read_text())
spec["theorem_names"] = ["BackboneSplitsChallenge." + k for k in proof_args]
config.write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n")

audit = root / "scripts/Audit.lean"
content = audit.read_text()
modules = sorted("BackboneSplits." + p.stem for p in (root / "BackboneSplits").glob("*.lean"))
tick = chr(96) * 2
edits = [
    (r"(^import all .*\n)+", "".join(f"import all {m}\n" for m in modules + ["BackboneSplits.Solution"])),
    (r"(?<=meta def paperResults : List \(String × Name\) :=\n)  \[[^\]]*\]",
     "  [" + ",\n   ".join(f'("{label}", {tick}BackboneSplitsProof.{name})'
                             for label, name in zip(labels, proof_args)) + "]"),
    (r"(?<=meta def solutionResults : List Name :=\n)  \[[^\]]*\]",
     "  [" + ",\n   ".join(tick + n for n in spec["theorem_names"]) + "]"),
]
for pattern, replacement in edits:
    content, count = re.subn(pattern, replacement, content, flags=re.M)
    assert count == 1
audit.write_text(content)
