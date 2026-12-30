"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "ExtraTaxon"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "law_total": ("Coloring", "law_total", "{X S : Type} [Fintype X] [Fintype S]"),
    "cut_total": ("Masks", "cut_total", "{X S E : Type} [Fintype X] [Fintype E]"),
    "cut_nonnegative": ("Scores", "cut_nonnegative", "{X S E : Type} [Fintype X] [Fintype E]"),
    "grid_spans": ("Masks", "grid_spans", "{X S : Type} [Fintype X]"),
    "test_iff": ("Masks", "test_iff", "{X S : Type} [Fintype X]"),
    "joint_gram_eq": ("Coloring", "joint_gram_eq", "{X S : Type} [Fintype X] [Fintype S]"),
    "projection_properties": ("Complete", "projection_properties", "{X S : Type} [Fintype X] [Fintype S]"),
    "equations_zero": ("Complete", "equations_zero", "{X S : Type} [Fintype X] [Fintype S]"),
    "equations_idempotent": ("Complete", "equations_idempotent", "{X S : Type} [Fintype X] [Fintype S]"),
    "entry_symmetry": ("Complete", "entry_symmetry", "{X S : Type} [Fintype X] [Fintype S]"),
    "equations_apply": ("Complete", "equations_apply", "{X S : Type} [Fintype X] [Fintype S]"),
    "equations_coordinate": ("Complete", "equations_coordinate", "{X S : Type} [Fintype X] [Fintype S]"),
    "complete_system": ("Complete", "complete_system", "{X S : Type} [Fintype X] [Fintype S]"),
    "complete_expansion": ("Complete", "complete_expansion", "{X S : Type} [Fintype X] [Fintype S]"),
    "equations_covariant": ("Covariance", "equations_covariant", "{X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]"),
    "entry_covariant": ("Covariance", "entry_covariant", "{X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]"),
    "entry_table": ("Covariance", "entry_table", "{X Y S : Type} [Fintype X] [Fintype Y] [Fintype S]"),
    "moment_eq": ("Moment", "moment_eq", "{X S : Type} [Fintype X] [Fintype S]"),
    "reduced_equations": ("Reduced", "reduced_equations", "{X S : Type} [Fintype X] [Fintype S]"),
    "entry_reduced": ("Reduced", "entry_reduced", "{X S : Type} [Fintype X] [Fintype S]"),
    "pythagoras": ("Complete", "pythagoras", "{X S : Type} [Fintype X] [Fintype S]"),
    "closest_fit": ("Complete", "closest_fit", "{X S : Type} [Fintype X] [Fintype S]"),
    "stable": ("Complete", "stable", "{X S : Type} [Fintype X] [Fintype S]"),
    "frame_bound": ("Complete", "frame_bound", "{X S : Type} [Fintype X] [Fintype S]"),
    "pair_score": ("Scores", "pair_score", "{X S : Type} [Fintype X] [Fintype S]"),
    "pair_zero": ("Scores", "pair_zero", "{X S : Type} [Fintype X] [Fintype S]"),
    "law_specializes": ("Coloring", "law_specializes", ""),
    "contrast_assemble": ("Table", "contrast_assemble", "{k : ℕ}"),
    "recover_assemble": ("Recovery", "recover_assemble", "{k : ℕ}"),
    "columns_independent": ("Recovery", "columns_independent", "{k : ℕ}"),
    "mixtureSpan_finrank": ("Recovery", "mixtureSpan_finrank", "{k : ℕ}"),
    "affine_dimension": ("Recovery", "affine_dimension", "{k : ℕ}"),
    "residual_iff_mem": ("Recovery", "residual_iff_mem", "{k : ℕ}"),
    "invariant_factorization": ("Recovery", "invariant_factorization", "{k : ℕ}"),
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
    imports = ["CellDefs"] if challenge else ["Reduced", "Scores", "Recovery"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open ExtraTaxon",
            "open Finset", "open scoped Classical", ""]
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
