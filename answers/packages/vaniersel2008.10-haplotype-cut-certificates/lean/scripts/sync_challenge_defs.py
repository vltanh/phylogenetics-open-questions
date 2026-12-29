"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "HaplotypeCuts"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "smallCutSpan_eq_top": ("BasisExistence", "smallCutSpan_eq_top", "{E V : Type*} [Fintype E]"),
    "cutCertificate_exists": ("BasisExistence", "cutCertificate_exists", "{E V : Type*} [Fintype E]"),
    "cut_basis_density": ("Counting", "cut_basis_density", ""),
    "certificate_density": ("Counting", "certificate_density", ""),
    "coordinate_small_separation": ("Haplotypes", "coordinate_small_separation", ""),
    "general_lbsha": ("Main", "general_lbsha", ""),
    "used_resolution_approximation": ("Main", "used_resolution_approximation", ""),
    "example_valid": ("Examples", "example_valid", ""),
    "example_optimal": ("Examples", "example_optimal", ""),
    "square_valid": ("Examples", "square_valid", ""),
    "square_incompatible": ("Examples", "square_incompatible", ""),
    "square_optimal": ("Examples", "square_optimal", ""),
    "alleleCompatible_iff": ("Greedy", "alleleCompatible_iff", ""),
    "incompatible_rows_lower_bound": ("Matching", "incompatible_rows_lower_bound", ""),
    "matching_resolution_approximation": ("Matching", "matching_resolution_approximation", ""),
    "greedy_correct": ("Greedy", "greedy_correct", ""),
    "greedy_resolution_approximation": ("Greedy", "greedy_resolution_approximation", ""),
    "mixed_resolves": ("Mixed", "mixed_resolves", "{J E : Type*} [Fintype J] [Fintype E] [LinearOrder E]"),
    "mixed_bound": ("Mixed", "mixed_bound", "{J E : Type*} [Fintype J] [Fintype E] {g : E → Genotype J} {H : Vertices J} {ℓ : ℕ} [LinearOrder E]"),
    "mixed_approximation": ("Mixed", "mixed_approximation", "{J E : Type*} [Fintype J] [Fintype E] {g : E → Genotype J} {H : Vertices J} {ℓ : ℕ} [LinearOrder E]"),
    "mpph_iff": ("Strip", "mpph_iff", "{J : Type*}"),
    "strip_iff": ("Strip", "strip_iff", "{J : Type*} [Fintype J] [DecidableEq J] {S : Finset (Genotype J)} {g : Genotype J} {i : J} {c : Bool}"),
    "strip_progress": ("Strip", "strip_progress", "{J : Type*} [Fintype J] [DecidableEq J] {S : Finset (Genotype J)} {g : Genotype J} {i : J} {c : Bool}"),
    "true_phase_passes": ("Parity", "true_phase_passes", "{J : Type*} {S : Finset (Genotype J)} {P : Finset (Haplotype J)} {g : Genotype J} {u v : Haplotype J} {i j : J}"),
    "unique_phase": ("Parity", "unique_phase", "{J : Type*} {S : Finset (Genotype J)} {P : Finset (Haplotype J)} {g : Genotype J} {i j : J} {r s : Bool}"),
    "forced_pair": ("Parity", "forced_pair", "{J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)} {P : Finset (Haplotype J)} {g : Genotype J} {u v : Haplotype J}"),
    "support_covers": ("Parity", "support_covers", "{J : Type*} [Fintype J] [LinearOrder J]"),
    "support_subset": ("Parity", "support_subset", "{J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)} {P : Finset (Haplotype J)}"),
    "fringe_nonempty": ("Graph", "fringe_nonempty", "{J : Type*} [Fintype J] {V : Vertices J} {E : Edges J}"),
    "small_step": ("Graph", "small_step", "{J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {v : Haplotype J}"),
    "phaseGraph_narrow": ("Graph", "phaseGraph_narrow", "{J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)}"),
    "tabulate_size": ("Tables", "tabulate_size", "{J : Type*} [Fintype J]"),
    "contract_fits": ("Tables", "contract_fits", "{J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {W : Tables J} {v : Haplotype J}"),
    "contract_total": ("Tables", "contract_total", "{J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {W : Tables J}"),
    "minimize_correct": ("Tables", "minimize_correct", "{J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {W : Tables J}"),
    "finish_exact": ("Residual", "finish_exact", "{J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)}"),
    "expand_valid": ("Solve", "expand_valid", "{J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)} {d : Genotype J → Bool} {g : Genotype J} {i : J} {c : Bool}"),
    "solve_exact": ("Solve", "solve_exact", "{J : Type*} [Fintype J] [LinearOrder J]"),
    "mpph_optimal": ("Solve", "mpph_optimal", "{J : Type*} [Fintype J] [LinearOrder J]"),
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
    imports = ["MixedDefs", "SolveDefs", "ExampleDefs"] if challenge else ["Mixed", "Solve", "Examples"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open HaplotypeCuts",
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
