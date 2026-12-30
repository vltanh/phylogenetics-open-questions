"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "MissingSeparators"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "full_criterion": ("Full", "full_criterion", "{V : Type} {R : V → V → Prop}"),
    "split_iff": ("Blocks", "split_iff", "{A C B : Type} {M : A → C → Option B} {S : Set (C × B)} {x y : C × B}"),
    "encode_rows": ("Blocks", "encode_rows", "{A C B : Type} {M : A → C → Option B} {S : Set (C × B)}"),
    "local_coverage": ("Blocks", "local_coverage", "{A C B : Type} {M : A → C → Option B} {x y : C × B} [Fintype A] [Fintype C] [Fintype B] {U : Finset (C × B)}"),
    "local_iff": ("Blocks", "local_iff", "{A C B : Type} [Fintype A] [Fintype C] [Fintype B]"),
    "enumeration_iff": ("Blocks", "enumeration_iff", "{A C B : Type} [Fintype A] [Fintype C] [Fintype B]"),
    "candidate_count": ("Blocks", "candidate_count", "{A C B : Type} [Fintype A] [Fintype C] [Fintype B]"),
    "local_count": ("Blocks", "local_count", "{A C B : Type} [Fintype A] [Fintype C] [Fintype B]"),
    "all_count": ("Blocks", "all_count", "{A C B : Type} [Fintype A] [Fintype C] [Fintype B]"),
    "uniform_bound": ("Blocks", "uniform_bound", "{A C B : Type} [Fintype A] [Fintype C] [Fintype B]"),
    "column_card": ("Main", "column_card", ""),
    "row_card": ("Main", "row_card", ""),
    "both_states_observed": ("Main", "both_states_observed", "{n : ℕ}"),
    "row_support_two": ("Main", "row_support_two", "{n : ℕ}"),
    "matrix_injective": ("Extras", "matrix_injective", "{n : ℕ}"),
    "piAdj_iff": ("Main", "piAdj_iff", "{n : ℕ}"),
    "piAdj_connected": ("Extras", "piAdj_connected", "{n : ℕ}"),
    "convex_star_completion": ("Main", "convex_star_completion", ""),
    "star_model": ("Star", "star_model", ""),
    "separation_iff": ("Main", "separation_iff", "{n : ℕ}"),
    "minimal_iff_choice": ("Main", "minimal_iff_choice", "{n : ℕ}"),
    "cut_injective": ("Main", "cut_injective", "{n : ℕ}"),
    "separator_family_card": ("Main", "separator_family_card", ""),
    "family_sound": ("Main", "family_sound", "{n : ℕ}"),
    "cutFin_card": ("Extras", "cutFin_card", "{n : ℕ}"),
    "mono_cut": ("Monochrome", "mono_cut", "{n : ℕ}"),
    "mono_iff": ("Monochrome", "mono_iff", "{n : ℕ}"),
    "mono_family": ("Monochrome", "mono_family", "{n : ℕ}"),
    "mono_small": ("Monochrome", "mono_small", "{n : ℕ}"),
    "mono_size": ("Monochrome", "mono_size", ""),
    "cut_solution": ("Covers", "cut_solution", "{n : ℕ}"),
    "cut_essential": ("Covers", "cut_essential", "{n : ℕ}"),
    "solution_injective": ("Covers", "solution_injective", "{n : ℕ}"),
    "cross_iff": ("Crossing", "cross_iff", "{n : ℕ}"),
    "cross_count": ("CrossCount", "cross_count", ""),
    "matrix_listed": ("Growth", "matrix_listed", "{n : ℕ}"),
    "output_size": ("Growth", "output_size", "{n : ℕ}"),
    "powers_win": ("Growth", "powers_win", ""),
    "obstruction": ("Growth", "obstruction", ""),
    "no_complete_bound": ("Growth", "no_complete_bound", ""),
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
                assert imp.startswith(("Mathlib.", "Lean.")) or imp.endswith("Defs"), imp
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
    imports = ["CountDefs"] if challenge else ["Growth"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open MissingSeparators",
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
