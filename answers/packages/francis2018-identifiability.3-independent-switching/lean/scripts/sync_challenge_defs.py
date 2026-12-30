"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "IndependentSwitching"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "feature_span_top": ("Spanning", "feature_span_top", "{S A : Type*} [Fintype S] [Fintype A]"),
    "sameWordLaw_moments": ("Words", "sameWordLaw_moments", "{S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]"),
    "hmm_identifiable": ("Identifiability", "hmm_identifiable", "{S T A : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]"),
    "state_count_identifiable": ("Identifiability", "state_count_identifiable", "{S T A : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]"),
    "finite_word_witness": ("Identifiability", "finite_word_witness", "{S T A : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]"),
    "block_law": ("Cutoff", "block_law", "{S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S]"),
    "block_identification": ("Cutoff", "block_identification", "{S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S] [Nonempty T]"),
    "minimal_order": ("Minimal", "minimal_order", "{S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S] [Nonempty T] [DecidableEq S] [DecidableEq T]"),
    "bounded_competitor": ("Minimal", "bounded_competitor", "{S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S] [Nonempty T] [DecidableEq S] [DecidableEq T]"),
    "inverseSwitchingKernel_mul": ("Kernel", "inverseSwitchingKernel_mul", ""),
    "switchingKernel_injective_iff": ("Kernel", "switchingKernel_injective_iff", ""),
    "independent_switching_identifiable": ("Kernel", "independent_switching_identifiable", ""),
    "fresh_coordinate_lumping": ("Lumping", "fresh_coordinate_lumping", "{S F A : Type*} [Fintype S] [Fintype F] [Fintype A]"),
    "quotient_law": ("Quotient", "quotient_law", "{F G A : Type*} [Fintype F] [Fintype G] [Fintype A] [Nonempty F] [Nonempty G]"),
    "binary_fair_fibre": ("Lumping", "binary_fair_fibre", ""),
    "binary_fibre_interval": ("Lumping", "binary_fibre_interval", ""),
    "fair_examples_same_word_law": ("Lumping", "fair_examples_same_word_law", ""),
    "fair_examples_separated": ("Lumping", "fair_examples_separated", ""),
    "fair_examples_not_emission_isomorphic": ("Lumping", "fair_examples_not_emission_isomorphic", ""),
    "pair_law_contrast": ("Mutation", "pair_law_contrast", "{X : Type*} [DecidableEq X] {A : Type*} [Fintype A] [DecidableEq A]"),
    "ordered_history_unique": ("Histories", "ordered_history_unique", "{X : Type*} [DecidableEq X]"),
    "unknown_fidelity": ("Calibration", "unknown_fidelity", "{X : Type*} [DecidableEq X]"),
    "power_solution": ("Elimination", "power_solution", "{S T : Type*} [Fintype S] [Fintype T] {n b : ℕ}"),
    "nonconstant_elimination": ("Elimination", "nonconstant_elimination", "{S T : Type*} [Fintype S] [Fintype T] {n b : ℕ} [Nonempty S] [Nonempty T]"),
    "exception_certificate": ("Exceptional", "exception_certificate", "{S T I : Type*} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] (F : I → S → ℕ) (G : I → T → ℕ) (i j : I) {a b : ℕ}"),
    "algebraic_exceptions": ("Exceptional", "algebraic_exceptions", "{S T I : Type*} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] (F : I → S → ℕ) (G : I → T → ℕ) (i j : I) {a b : ℕ}"),
    "joint_mutation": ("Profiles", "joint_mutation", "{X : Type*} [DecidableEq X] {A : Type*} [Fintype A] [DecidableEq A]"),
    "landmark_rates": ("Landmarks", "landmark_rates", "{X A I : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype I] [LinearOrder I]"),
    "fixed_fibre": ("Fibre", "fixed_fibre", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "finite_fibre": ("Fibre", "finite_fibre", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "generic_parameters": ("Fibre", "generic_parameters", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "family_block_law": ("Cube", "family_block_law", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "family_identification": ("Cube", "family_identification", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "persistent_model": ("Persistent", "persistent_model", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "persistent_equivalence": ("Persistent", "persistent_equivalence", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "pure_comparison": ("Persistent", "pure_comparison", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "tripod_identity": ("Tripod", "tripod_identity", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}"),
    "fresh_tripod": ("Tripod", "fresh_tripod", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}"),
    "tripod_identification": ("Tripod", "tripod_identification", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "local_obstruction": ("Local", "local_obstruction", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}"),
    "quartet_identity": ("Quartet", "quartet_identity", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X}"),
    "crossing_quartet": ("Quartet", "crossing_quartet", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X}"),
    "spin_collapse": ("Quartet", "spin_collapse", ""),
    "binary_identification": ("Quartet", "binary_identification", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "walsh_orthogonal": ("Walsh", "walsh_orthogonal", "{I : Type*} [Fintype I] [DecidableEq I]"),
    "walsh_eigenvalue": ("Walsh", "walsh_eigenvalue", "{I : Type*} [Fintype I] [DecidableEq I]"),
    "walsh_equivalence": ("Walsh", "walsh_equivalence", "{I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]"),
    "rate_coordinate": ("Rates", "rate_coordinate", ""),
    "cost_coordinate": ("Rates", "cost_coordinate", ""),
    "signed_product": ("Rates", "signed_product", "{I : Type*} [Fintype I]"),
    "rate_equations": ("Rates", "rate_equations", "{I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]"),
    "row_matching": ("Collisions", "row_matching", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}"),
    "collision_test": ("Collisions", "collision_test", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "frozen_equivalence": ("Collisions", "frozen_equivalence", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "collision_exists": ("Collisions", "collision_exists", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "prescribed_matching": ("Locus", "prescribed_matching", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}"),
    "prescribed_rates": ("Locus", "prescribed_rates", "{r : \u2115}"),
    "rate_data_exists": ("Locus", "rate_data_exists", "{r : \u2115}"),
    "collision_locus": ("Locus", "collision_locus", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "collision_candidates": ("Collisions", "collision_candidates", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
    "matched_candidates": ("Collisions", "matched_candidates", "{X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}"),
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
    imports = ["QuartetDefs", "ReducedDefs", "WalshDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open IndependentSwitching",
            "open Finset Matrix Kronecker Polynomial", "open scoped Classical", ""]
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
