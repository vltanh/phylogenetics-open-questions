"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "StrandFibres"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "observation_invariant": ("Algebra", "observation_invariant", "{ι : Type*} [Fintype ι]"),
    "perturb_interior": ("Interior", "perturb_interior", "{ι : Type*} [Fintype ι]"),
    "perturb_not_relabelled": ("Algebra", "perturb_not_relabelled", "{ι : Type*} [Fintype ι]"),
    "perturb_tendsto": ("Interior", "perturb_tendsto", "{ι : Type*} [Fintype ι]"),
    "extended_observation_invariant": ("Algebra", "extended_observation_invariant", "{ι : Type*} [Fintype ι]"),
    "collision_iff_not_asymmetric": ("FourState", "collision_iff_not_asymmetric", ""),
    "collision_involution": ("FourState", "collision_involution", ""),
    "dna_simple": ("Threshold", "dna_simple", ""),
    "exceptional_family": ("FourState", "exceptional_family", ""),
    "flow_separated": ("Basis", "flow_separated", "{ι : Type*} [Fintype ι]"),
    "identify_views": ("Views", "identify_views", "{ι R : Type*} [Fintype ι]"),
    "identify_pair": ("Views", "identify_pair", "{ι : Type*} [Fintype ι]"),
    "interior_criterion": ("Threshold", "interior_criterion", ""),
    "neutral": ("Operations", "neutral", "{ι : Type*} [Fintype ι]"),
    "channel_product": ("Operations", "channel_product", "{ι : Type*} [Fintype ι]"),
    "mixing_serial": ("Contraction", "mixing_serial", "{ι : Type*} [Fintype ι]"),
    "intensity_difference": ("Contraction", "intensity_difference", "{ι : Type*} [Fintype ι]"),
    "intensity_strict": ("Contraction", "intensity_strict", "{ι : Type*} [Fintype ι]"),
    "solve_contrast": ("Score", "solve_contrast", "{ι : Type*} [Fintype ι]"),
    "score_maximum": ("Score", "score_maximum", "{X ι : Type*} [Nonempty X] [Fintype ι]"),
    "root_resolution": ("Root", "root_resolution", "{X ι : Type*} [Nonempty X] [Fintype ι]"),
    "resolve_branches": ("Root", "resolve_branches", "{X ι : Type*} [Nonempty X] [Fintype ι]"),
    "pair_clade": ("Canopy", "pair_clade", "{X : Type*}"),
    "recover_topology": ("Recover", "recover_topology", "{X ι : Type*} [Nonempty X] [Fintype ι]"),
    "recover_channels": ("Recover", "recover_channels", "{X ι : Type*} [Nonempty X] [Fintype ι]"),
    "labels_commute": ("Label", "labels_commute", "{X ι : Type*} [Fintype ι]"),
    "dlc_order": ("Label", "dlc_order", "{ι : Type*}"),
    "identify_order": ("Label", "identify_order", "{X ι : Type*} [Nonempty X] [Fintype ι]"),
    "rooted_identification": ("Label", "rooted_identification", "{X ι : Type*} [Nonempty X] [Fintype ι]"),
    "edge_witness": ("Example", "edge_witness", ""),
    "strict_example": ("Trio", "strict_example", ""),
}

CONFIG = {
    "challenge_module": LIBRARY + ".Challenge",
    "solution_module": LIBRARY + ".Solution",
    "theorem_names": [NAMESPACE + "." + n for n in TARGETS],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}


def arguments(body):
    """Read positional arguments from the result's outer binders."""
    s = body.strip()
    names = []
    while s[0] in "({[":
        closing = {"(": ")", "{": "}", "[": "]"}[s[0]]
        depth = 1
        for end in range(1, len(s)):
            depth += (s[end] == s[0]) - (s[end] == closing)
            if not depth:
                break
        if s[0] == "(":
            names.extend(s[1:end].split(":")[0].split())
        s = s[end+1:].strip()
    assert s.startswith(":"), s
    return " ".join(names)


def read_targets():
    """Take each signature from its labelled declaration."""
    files = sorted((ROOT / LIBRARY).glob("*.lean"))
    sources = {p.stem: p.read_text() for p in files}
    for module, source in sources.items():
        assert not re.search(r"^\s*(axiom|constant)\b|\b(sorry|admit|native_decide)\b", source, re.M)
        if module.endswith("Defs"):
            assert not re.search(r"\b(?:theorem|lemma)\b", source)
            for imp in re.findall(r"^(?:public )?import (\S+)", source, re.M):
                assert imp.startswith(("Mathlib.", "Lean.", "Init.")) or imp.endswith("Defs"), imp
    heads = {}
    for key, (module, reference, section) in TARGETS.items():
        name = reference.rsplit(".", 1)[1] if "." in reference else reference
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if section:
            body = " " + section + "\n    " + body.strip()
        heads[key] = (label, body)
    return files, heads


def wrappers(heads, challenge):
    imports = ["ExampleDefs", "ScoreDefs"] if challenge else ["Trio", "Score"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open StrandFibres",
            "open Finset", "open scoped Classical Topology", ""]
    for name, (_, body) in heads.items():
        _, reference, _ = TARGETS[name]
        proof = "sorry" if challenge else f"exact {LIBRARY}.{reference} {arguments(body)}".rstrip()
        theorem = "theorem " + name + body + " := by\n  " + proof
        out.extend([theorem, ""])
    return "\n".join(out) + "\nend " + NAMESPACE + "\n"


def audit(files):
    text = (ROOT / "scripts" / "Audit.template.txt").read_text()
    imports = ["import all " + LIBRARY + "." + p.stem for p in files]
    imports.append("import all " + CONFIG["solution_module"])
    text = text.replace("__IMPORTS__", "\n".join(imports))
    text = text.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
        '("' + n + '", ' + chr(96)*2 + LIBRARY + "." + ref + ")"
        for n, (_, ref, _) in TARGETS.items()) + "]")
    text = text.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
        chr(96)*2 + n for n in CONFIG["theorem_names"]) + "]")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    files, heads = read_targets()
    for path, content in {
        PAL / "Challenge.lean": wrappers(heads, True),
        PAL / "Solution.lean": wrappers(heads, False),
        PAL / "comparator.json": json.dumps(CONFIG, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit(files),
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
