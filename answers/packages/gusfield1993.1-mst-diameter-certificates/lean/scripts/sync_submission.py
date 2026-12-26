#!/usr/bin/env python3
"""Generate and check independent definitions, proof replay, and target wrappers.

This is a source synchronization check, not a Lean parser or kernel check.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
MODULES = ["Defs", "EditDefs", "Routes", "Traversal", "Certificates", "Stars", "Images", "Edits", "Cuts"]
CONTEXT = {
    "Traversal": "variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}",
    "Certificates": "variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}",
    "Stars": "variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}",
    "Images": "variable {α β : Type*} [DecidableEq α] [DecidableEq β]",
    "Edits": "variable {α : Type*}",
    "Cuts": "variable {α ι : Type*} [DecidableEq α] [Fintype ι]",
}
# module, original declaration, target name, paper location, proof arguments
TARGETS = [
    ("Traversal", "Tree.open_walk", "tree_open_walk", "Theorem 1", "hd t"),
    ("Certificates", "mst_endpoint_bound", "mst_endpoint_bound", "Theorem 2, endpoints", "hd hM t hS a b ha hb"),
    ("Certificates", "mst_diameter_bound", "mst_diameter_bound", "Theorem 2, diameter", "hd hM hD t hS"),
    ("Certificates", "mst_star_upper", "mst_star_upper", "Corollary 3, star comparison", "hd hM hD"),
    ("Certificates", "certified_ratio", "certified_ratio", "Corollary 3, certified ratio", "hd hM hD hW hpos"),
    ("Certificates", "ratio_improves_prior", "ratio_improves_prior", "Corollary 3, prior bound", "hd hM hD hk hpos"),
    ("Certificates", "ratio_strict_iff", "ratio_strict_iff", "Corollary 3, strictness", "hk hpos"),
    ("Certificates", "mst_is_optimal_of_diameter", "mst_is_optimal_of_diameter", "Corollary 3, exactness", "hd hM hD"),
    ("Certificates", "endpoint_path_certificate", "endpoint_path_certificate", "Theorem 4", "hd ha hb hH t ht"),
    ("Stars", "star_distance_law", "star_distance_law", "Theorem 5, pseudometric", "m ha hb"),
    ("Stars", "sharp_star_diameter", "sharp_star_diameter", "Theorem 5, diameter", "m ha hab"),
    ("Stars", "sharp_star_mst", "sharp_star_mst", "Theorem 5, MST", "m hm ha hab"),
    ("Stars", "sharp_star_optimum", "sharp_star_optimum", "Theorem 5, optimum", "m hm ha hab"),
    ("Stars", "sharp_parameters", "sharp_parameters", "Theorem 6", "m hm M D hD hlo hhi"),
    ("Images", "mst_isometric_image", "mst_isometric_image", "Lemma 7, MST", "hda hdb f hf hM"),
    ("Images", "diameter_isometric_image", "diameter_isometric_image", "Lemma 7, diameter", "f hf hD"),
    ("Edits", "edit_distance_law", "edit_distance_law", "Theorem 8, edit metric", ""),
    ("Edits", "editNat_empty", "editNat_empty", "Theorem 8, empty string", "s"),
    ("Edits", "homopolymer_distance", "homopolymer_distance", "Theorem 8, distance", "a b hne p q"),
    ("Edits", "homopolymer_isometry", "homopolymer_isometry", "Theorem 8, realization", "m a b x y"),
    ("Edits", "homopolymer_mst", "homopolymer_mst", "Theorem 8, actual MST", "m hm a b hab"),
    ("Edits", "homopolymer_diameter", "homopolymer_diameter", "Theorem 8, actual diameter", "m a b hab"),
    ("Edits", "homopolymer_optimum", "homopolymer_optimum", "Theorem 8, actual optimum", "m hm a b hab"),
    ("Cuts", "split_certificate_bound", "split_certificate_bound", "Theorem 9", "hd c w hc hN a b ha hb t ht"),
    ("Cuts", "split_diameter_certificate", "split_diameter_certificate", "Theorem 9, residual diameter", "hd c w hc hN hR t ht"),
    ("Cuts", "exact_cut_lower_bound", "exact_cut_lower_bound", "Corollary 10, metric lower bound", "hd hne c w hc he t ht"),
    ("Cuts", "exact_cut_realization", "exact_cut_realization", "Corollary 10, actual realization", "hd hne c w hc he t ht hw"),
]


def without_imports(text):
    return re.sub(r"(?m)^import .*\n", "", text).strip() + "\n"


def replay_source(text):
    body = without_imports(text)
    return re.sub(r"(?m)^(namespace|end) MSTCertificates$", r"\1 MSTCertificatesReplay", body)


def output_files():
    sources = {m: (LEAN / "MSTCertificates" / f"{m}.lean").read_text() for m in MODULES}
    definitions = "\n".join(replay_source(sources[m]) for m in ["Defs", "EditDefs"])
    replay = "\n".join(f"-- BEGIN REPLAY {m}.lean\n{replay_source(sources[m])}-- END REPLAY {m}.lean\n"
                       for m in MODULES)
    preamble = "namespace MSTCertificatesChallenge\n\nopen MSTCertificatesReplay\nopen scoped BigOperators\n\n"
    challenge = "import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n" + definitions + "-- END SHARED DEFINITIONS\n\n" + preamble
    solution = "import Mathlib\n\n" + replay + "\n" + preamble
    for module, source, target, paper, args in TARGETS:
        match = re.search(r"(?m)^(?:@\[[^\n]*\]\s*)?theorem\s+" + re.escape(source) + r"(?=[\s{(])([\s\S]*?)\s*:=\s*by", sources[module])
        if not match:
            raise ValueError(f"Could not locate target header: {module}.{source}")
        header = "theorem " + target + re.sub(r"\bTree\b", "MSTCertificatesReplay.Tree", match.group(1))
        context = "section\n" + CONTEXT[module] + "\n\n/-- " + paper + ". -/\n"
        challenge += context + header + " := by\n  sorry\n\nend\n\n"
        solution += context + header + " := by\n  exact MSTCertificatesReplay." + source + (" " + args if args else "") + "\n\nend\n\n"
    challenge += "end MSTCertificatesChallenge\n"
    solution += "end MSTCertificatesChallenge\n"
    names = ["MSTCertificatesChallenge." + t[2] for t in TARGETS]
    comp = {"challenge_module": "MSTCertificates.Challenge", "solution_module": "MSTCertificates.Solution",
            "theorem_names": names, "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
    targets = [{"module": t[0], "source": t[1], "theorem": t[2], "paper": t[3]} for t in TARGETS]
    audit = "import MSTCertificates\n\n" + "\n".join("#print axioms MSTCertificates." + t[1] for t in TARGETS) + "\n"
    return {
        LEAN / "palomar/MSTCertificates/Challenge.lean": challenge,
        LEAN / "palomar/MSTCertificates/Solution.lean": solution,
        LEAN / "palomar/MSTCertificates/comparator.json": json.dumps(comp, indent=2) + "\n",
        ROOT / "checks/targets.json": json.dumps(targets, indent=2) + "\n",
        LEAN / "scripts/Audit.lean": audit,
    }, sources


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files, sources = output_files()
    for path, text in files.items():
        if args.check:
            assert path.read_text() == text, f"Outdated generated source: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    for name, text in sources.items():
        assert not re.search(r"\b(sorry|admit|axiom)\b", text), f"Unproved source token in {name}"
    solution = files[LEAN / "palomar/MSTCertificates/Solution.lean"]
    assert not re.search(r"\b(sorry|admit|axiom)\b", solution)
    challenge = files[LEAN / "palomar/MSTCertificates/Challenge.lean"]
    assert len(re.findall(r"\bsorry\b", challenge)) == len(TARGETS)
    assert re.findall(r"(?m)^import (.*)$", challenge) == ["Mathlib"]
    assert re.findall(r"(?m)^import (.*)$", solution) == ["Mathlib"]
    print(f"{len(TARGETS)} targets with synchronized definitions, proofs, and wrappers; no implementation proof holes.")


if __name__ == "__main__":
    main()
