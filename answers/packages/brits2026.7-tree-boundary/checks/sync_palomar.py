"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "BoundaryTrees"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "invert": "U g",
    "signal": "U V u v",
    "powers": "U V u v r s h",
    "extract": "U u S a ha s es h",
    "contrast": "U V u v S T a b ha hb",
    "scale": "D r p",
    "meeting": "D S T s z r p",
    "fits": "D S T proper proper' U V u v",
    "slices": "D S T proper proper' U V u v",
    "bridge": "D S proper U Q u q",
    "factors": "m r p e",
    "jc_peak": "r p e",
    "k2_peak": "r p e",
    "k3_peak": "r p",
    "greatest": "D e S T proper proper' U V u v",
    "noise": "D e c S T proper proper' U V u v fit",
    "mix": "N c a",
    "scores": "N D p c v r",
    "regions": "N M D p",
    "overlap": "N M D p",
    "explain": "N D p Q",
    "new_points": "N M D p Q",
    "local_size": "N",
    "compact": "N M D p c d u v",
    "intersects": "N M D p",
    "carry": "N M m n D p c d u v j r z i h",
    "classes": "N M m n D p c d u v k r z",
    "blind": "N M D p c d u v a b ha hb k s h i j",
    "faces": "N M D p E F e f h z",
    "new_face": "N M D p s h i j",
    "tree_unique": "u v",
    "supported_tree_comparison": "hn u t model ctmc",
    "target": "D anchor t Q q",
    "tree_intersection": "D h u v",
    "any_tree": "z D h o Q q",
    "triple": "o D Q t x y z",
    "quartet": "o D Q t x y z w h",
    "three_port_boundary": "f A B hf hbound hA hB hweight",
    "three_port_connectors": "f A B hf hbound hA hB hweight hcase",
    "pendant": "f A B l r z i j k",
    "two_nonidentity_backbone_obstruction": "a b A B ha ha1 hb hb1 hA hB",
    "separation": "H",
    "translation": "H D",
    "isolate_cycle": "H D c a h i",
    "local_test": "H D T c a h i m",
    "no_strict": "H D T c a h z i",
    "reduces": "H D T c a h m",
    "replace": "C D b d i m g z",
    "assembly": "H D c a h k m",
    "specified": "H D Q c a h T",
    "criterion": "H D Q z c a h",
    "lift": "H D d",
    "jc": "H D d m",
    "displayed": "P F up full D d m",
    "sunlet": "D z m",
    "non_tree": "D p"
}
files = sorted((root / library).glob("*.lean"))
source = "\n".join(p.read_text() for p in files)
heads = {}
for n, body in re.findall(r"^theorem Proof\.(\w+)([\s\S]*?) := by\n", source, re.M):
    assert n not in heads and "theorem " not in body
    heads[n] = "theorem " + n + body.replace('(_hn :', '(hn :') + " := by\n  "
assert set(heads) == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", p.read_text()), p
definitions = (root / library / "Defs.lean").read_text()
assert not re.search(r"^(?:lemma|theorem)\s", definitions, re.M)
assert all(n.startswith("Mathlib.") for n in
           re.findall(r"^(?:public )?import (\S+)", definitions, re.M))
config = {
    "challenge_module": library + ".Challenge",
    "solution_module": library + ".Solution",
    "theorem_names": [namespace + "." + n for n in targets],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
audit = (root / "scripts" / "Audit.template.txt").read_text()
imports = ["import all " + library + "." + p.stem for p in files]
imports.append("import all " + library)
imports.append("import all " + config["solution_module"])
audit = audit.replace("__IMPORTS__", "\n".join(imports))
audit = audit.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
    '("' + n + '", ``' + library + ".Proof." + n + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def wrappers(challenge):
    header = f"""module

public import {library}{'.Examples' if challenge else ''}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open BoundaryTrees Finset
"""
    body = []
    for n, args in targets.items():
        proof = "sorry" if challenge else f"exact Proof.{n} {args}".rstrip()
        body.append(heads[n] + proof)
    return header + "\n" + "\n\n".join(body) + "\n\nend " + namespace + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    for path, content in {
        directory / "Challenge.lean": wrappers(True),
        directory / "Solution.lean": wrappers(False),
        directory / "comparator.json": json.dumps(config, indent=2) + "\n",
        root / "scripts" / "Audit.lean": audit,
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
