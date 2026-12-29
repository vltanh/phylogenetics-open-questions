"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "FitchCompletion"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "deepest_mark_characterization": ("Claims", "deepest_mark_characterization", ""),
    "anchor_chain": ("Reduction", "anchor_chain", ""),
    "missing_trans": ("Ranking", "missing_trans", ""),
    "spine_prescribed": ("Spine", "spine_prescribed", "{V : Type} [Fintype V]"),
    "tournament_input": ("Claims", "tournament_input", ""),
    "vertex_certificate": ("Certificates", "vertex_certificate", ""),
    "forward_realization": ("Reduction", "forward_realization", ""),
    "efficient_forward": ("LinearScale", "efficient_forward", ""),
    "completion_extract": ("Reduction", "completion_extract", ""),
    "reduction_iff": ("Reduction", "reduction_iff", ""),
    "quadratic_reduction": ("Reduction", "quadratic_reduction", ""),
    "approximation_transfer": ("Approximation", "approximation_transfer", ""),
    "approximation_ratio": ("Approximation", "approximation_ratio", ""),
    "linear_transfer": ("LinearScale", "linear_transfer", ""),
    "largest_sub": ("OrderedDeletion", "largest_sub", "{V : Type} {F H : Digraph V}"),
    "closed_fitch": ("OrderedDeletion", "closed_fitch", "{V : Type} {F : Digraph V} [Fintype V]"),
    "oriented_comparable": ("OrderedDeletion", "oriented_comparable", "{V : Type} {F : Digraph V}"),
    "ordered_deletion": ("OrderedDeletion", "ordered_deletion", "{V : Type} [Fintype V]"),
    "forest_iff": ("Forest", "forest_iff", "{V : Type} [Fintype V]"),
    "branch_rule": ("Search", "branch_rule", "{V : Type} [Fintype V] {R : Digraph V} {a b c : V}"),
    "terminal_rule": ("Search", "terminal_rule", "{V : Type} [Fintype V] {G R : Digraph V} {k : ℕ}"),
    "search_progress": ("Search", "search_progress", "{V : Type} [Fintype V] {G R : Digraph V} {b c : V}"),
    "deletion_search": ("Search", "deletion_search", "{V : Type} [Fintype V]"),
    "input_structure": ("Ranking", "input_structure", "{n : ℕ}"),
    "fit_sub": ("Ranking", "fit_sub", "{n : ℕ}"),
    "fit_fitch": ("Spine", "fit_fitch", "{n : ℕ}"),
    "original_order": ("Ranking", "original_order", "{n : ℕ} {G : Matrix n}"),
    "fit_dominates": ("Ranking", "fit_dominates", "{n : ℕ} {G : Matrix n}"),
    "fit_identity": ("Arrangement", "fit_identity", "{n : ℕ} {G : Matrix n}"),
    "wire_cost": ("OrderedDeletion", "wire_cost", "{n : ℕ} {G : Matrix n}"),
    "deletion_iff": ("Arrangement", "deletion_iff", "{n : ℕ}"),
    "linear_iff": ("OrderedDeletion", "linear_iff", "{n : ℕ}"),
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
    imports = ["SearchDefs"] if challenge else ["LinearScale", "Search"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open FitchCompletion",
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
