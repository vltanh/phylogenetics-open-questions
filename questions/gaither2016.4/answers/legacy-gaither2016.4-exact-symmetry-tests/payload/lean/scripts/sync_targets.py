#!/usr/bin/env python3
"""Generate or compare independent Challenge/Solution signatures from reviewed targets.

Definitions are copied literally. Challenge imports Mathlib alone. Solution imports
the actual proof library. Intentional proof holes occur only in Challenge.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Patterns", "rawScore_action", "s x", "Lemma 2.1"),
    ("ExactTest", "rankP_count_bound", "f alpha ha", "Lemma 2.2"),
    ("ExactTest", "invariant_law_size", "w wnonneg wnorm winv alpha ha", "Theorem 2.3"),
    ("ExactTest", "productLaw_invariant", "w hsym s x", "Theorem 2.3"),
    ("ExactTest", "productLaw_normalized", "w hnorm", "Theorem 2.3"),
    ("ExactTest", "independent_locus_size", "w wnonneg wnorm wsym alpha ha", "Theorem 2.3"),
    ("Convolution", "foldedPolynomial_subsets", "r", "Theorem 3.1"),
    ("Convolution", "site_factorization", "r", "Theorem 3.1"),
    ("Convolution", "site_histogram_coefficient", "r t", "Theorem 3.1"),
    ("Convolution", "grouped_orientation_count", "r", "Theorem 3.1"),
    ("Convolution", "groupedData_score", "r a", "Theorem 3.1"),
    ("Convolution", "groupedData_flip", "r s", "Theorem 3.1"),
    ("Convolution", "signedSums_length", "vs", "Theorem 4.1"),
    ("Convolution", "signedSums_count_step", "v z vs", "Theorem 4.1"),
    ("Convolution", "signedSums_count_signs", "vs z", "Theorem 4.1"),
    ("Convolution", "signedSums_ofFn", "n c s", "Theorem 4.1"),
    ("Convolution", "zero_row_doubles", "z vs", "Theorem 4.1; Proposition 5.1"),
    ("Convolution", "zero_row_tail_probability", "vs t", "Proposition 5.1"),
    ("CutEncoding", "graph_score_cut", "g s", "Theorem 4.2"),
    ("CutEncoding", "graph_threshold_iff", "g K", "Theorem 4.2"),
    ("Linkage", "orbitP_floor", "x", "Proposition 5.1"),
    ("Linkage", "single_locus_pvalue", "x", "Proposition 5.1"),
    ("Linkage", "independent_repetitions_pvalue", "r hr", "Proposition 5.1"),
    ("Linkage", "linked_repetition_rejects", "r hr alpha ha", "Proposition 5.1"),
    ("Power", "signed_second_moment", "a", "Theorem 6.1"),
    ("Power", "realSignTail_energy_bound", "c t ht", "Theorem 6.1"),
    ("Power", "realSignedScore_restrict", "c s hz eps", "Theorem 6.1"),
    ("Power", "matrixEnergy_restrict", "c s hz", "Theorem 6.1"),
    ("Power", "realSignTail_support_bound", "c s hz t ht", "Theorem 6.1"),
    ("Power", "realSignTail_le_activeCertificate", "c", "Theorem 6.1"),
    ("Power", "activeCertificate_le_energyCertificate", "c", "Theorem 6.1"),
    ("Power", "orbitP_le_alignmentCertificate", "x", "Theorem 6.1"),
    ("Power", "alignmentCertificate_size", "w wnonneg wnorm winv alpha ha", "Theorem 6.1"),
    ("LocusBounds", "siteContrast_l1_le_one", "x", "Lemma 6.2"),
    ("LocusBounds", "locusContrast_l1_le_length", "x", "Lemma 6.2"),
    ("LocusBounds", "locusContrast_energy_le_length_sq", "x", "Lemma 6.2"),
    ("LocusBounds", "alignmentEnergy_le_sum_length_sq", "x", "Lemma 6.2"),
    ("LocusBounds", "alignmentEnergy_le_card_mul_bound_sq", "x b hb hlength", "Lemma 6.2"),
    ("Power", "energyCertificate_rejects_of_signal", "c a b alpha ha hb hsignal hthreshold halpha", "Theorem 6.3"),
    ("Power", "certificate_power_from_centered_budget", "w c mu wnonneg wnorm B E delta alpha hdelta halpha hsignal henergy hbudget hlevel", "Theorem 6.3"),
    ("Classification", "true_label_unique_nonrejected", "p truth alpha htrue hwrong", "Theorem 7.1"),
    ("Classification", "wrong_unique_implies_true_rejected", "p truth alpha h", "Theorem 7.1"),
    ("Classification", "wrong_unique_mass_bound", "w wnonneg p truth alpha _ha hvalid", "Theorem 7.1"),
]


def signature(module, name):
    text = (ROOT / "LocusSymmetry" / f"{module}.lean").read_text()
    match = re.search(rf"\btheorem {re.escape(name)}\b[\s\S]*? := by", text)
    if not match:
        raise ValueError(f"missing theorem signature: {module}.{name}")
    return match.group(0)[:-len(" := by")]


def generated():
    defs = (ROOT / "LocusSymmetry/Defs.lean").read_text()
    begin = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS\n"
    block = defs[defs.index(begin):defs.index(end) + len(end)]
    header = "\nnoncomputable section\nattribute [local instance] Classical.propDecidable\nopen scoped BigOperators\nnamespace LocusSymmetryChallenge\nopen LocusSymmetry\n\n"
    challenge = "import Mathlib\n\n/- Independent targets; the intentional proof holes are benchmark statements. -/\n\n" + block + header
    solution = "import LocusSymmetry.Main\n\n/- Source-reviewed proof draft; compilation and axiom audit have not been run. -/\n" + header
    for module, name, args, paper in TARGETS:
        common = f"/-- {paper}. -/\n" + signature(module, name)
        challenge += common + " := by\n  sorry\n\n"
        solution += common + f" := by\n  exact LocusSymmetry.{name} {args}\n\n"
    challenge += "end LocusSymmetryChallenge\n"
    solution += "end LocusSymmetryChallenge\n"
    config = {
        "challenge_module": "LocusSymmetry.Challenge",
        "solution_module": "LocusSymmetry.Solution",
        "theorem_names": [f"LocusSymmetryChallenge.{t[1]}" for t in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    destination = ROOT / "palomar/LocusSymmetry"
    for name, content in generated().items():
        path = destination / name
        if args.check:
            assert path.read_text() == content, f"stale {path}; rerun sync_targets.py"
        else:
            path.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} {len(TARGETS)} literal target signatures and shared definitions")


if __name__ == "__main__":
    main()
