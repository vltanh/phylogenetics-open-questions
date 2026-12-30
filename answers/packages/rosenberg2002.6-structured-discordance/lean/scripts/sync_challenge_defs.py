"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "Discordance"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "clock_equation": ("Clock", "Proof.clock_equation", "{S : Type*} [Fintype S]"),
    "clock_law": ("Clock", "Proof.clock_law", "{S Y : Type*} [Fintype S] [Fintype Y]"),
    "resolvent_span": ("Pencil", "Proof.resolvent_span", "{V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Fintype I]"),
    "clock_cutoff": ("ClockComparison", "Proof.clock_cutoff", "{S T I : Type*} [Fintype S] [Fintype T] [Fintype I]"),
    "clock_conditional": ("ClockPosterior", "Proof.clock_conditional", "{S : Type*} [Fintype S]"),
    "clock_posterior": ("ClockPosterior", "Proof.clock_posterior", "{S T I : Type*} [Fintype S] [Fintype T] [Fintype I]"),
    "triplet_frequency": ("Triplet", "Proof.triplet_frequency", ""),
    "calibration_range": ("Triplet", "Proof.calibration_range", ""),
    "triplet_recovery": ("Recovery", "Proof.triplet_recovery", ""),
    "exchange_criterion": ("Exceptions", "Proof.exchange_criterion", ""),
    "triplet_alias": ("Alias", "Proof.triplet_alias", ""),
    "causes_split": ("Causes", "Proof.causes_split", ""),
    "causes_law": ("Causes", "Proof.causes_law", ""),
    "triplet_attribution": ("TripletPosterior", "Proof.triplet_attribution", ""),
    "coupling_mismatch_lower": ("Transport", "Proof.coupling_mismatch_lower", ""),
    "attain_mandatory_mismatch": ("Transport", "Proof.attain_mandatory_mismatch", ""),
    "sharp_bounded_exchange": ("Bounds", "Proof.sharp_bounded_exchange", ""),
    "exchange_interval": ("Bounds", "Proof.exchange_interval", "{T : Type*} [Fintype T]"),
    "binary_cost": ("Bounds", "Proof.binary_cost", ""),
    "binary_concordance_interval": ("Bounds", "Proof.binary_concordance_interval", ""),
    "sharp_joint": ("Origin", "Proof.sharp_joint", "{T : Type*} [Fintype T] [DecidableEq T]"),
    "table_equivalence": ("Origin", "Proof.table_equivalence", "{T : Type*} [Fintype T] [DecidableEq T]"),
    "table_fraction": ("Origin", "Proof.table_fraction", "{T : Type*} [Fintype T] [DecidableEq T]"),
    "sharp_attribution": ("Attribution", "Proof.sharp_attribution", "{T : Type*} [Fintype T] [DecidableEq T]"),
    "fixed_attribution": ("Attribution", "Proof.fixed_attribution", "{T : Type*} [Fintype T] [DecidableEq T]"),
    "exposure_increment": ("Exposure", "Proof.exposure_increment", ""),
    "three_exposure_decay": ("Exposure", "Proof.three_exposure_decay", ""),
    "recover_hazard": ("Exposure", "Proof.recover_hazard", ""),
    "two_exposure_alias": ("Exposure", "Proof.two_exposure_alias", ""),
    "two_exposure_law": ("Exposure", "Proof.two_exposure_law", ""),
    "positive_exposure_ratio_interval": ("Exposure", "Proof.positive_exposure_ratio_interval", ""),
    "recover_response": ("Patterns", "Proof.recover_response", "{I : Type*} [DecidableEq I]"),
    "recover_contrast": ("Patterns", "Proof.recover_contrast", "{I : Type*} [DecidableEq I]"),
    "pattern_prob": ("Patterns", "Proof.pattern_prob", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "expected_contrast": ("Patterns", "Proof.expected_contrast", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "observation_sum": ("Moments", "Proof.observation_sum", "{I J : Type*} [Fintype J] [Fintype I] [DecidableEq I]"),
    "mechanism_law": ("History", "Proof.mechanism_law", "{I Y : Type*} [Fintype Y]"),
    "observation_law": ("History", "Proof.observation_law", "{I J H Y : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J]"),
    "attribution_law": ("History", "Proof.attribution_law", "{I J H Y : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J]"),
    "separate_weights": ("Moments", "Proof.separate_weights", "{J : Type*} [Fintype J]"),
    "spectral_match": ("Comparison", "Proof.spectral_match", "{I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]"),
    "panel_match": ("Comparison", "Proof.panel_match", "{I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]"),
    "panel_cutoff": ("Comparison", "Proof.panel_cutoff", "{I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]"),
    "real_cutoff": ("Rates", "Proof.real_cutoff", "{I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]"),
    "sampling_lower_bound": ("Sharp", "Proof.sampling_lower_bound", "{I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]"),
    "rate_locus": ("Rates", "Proof.rate_locus", "{I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]"),
    "matches_law": ("History", "Proof.matches_law", "{I J H Y I' H' : Type*} [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']"),
    "fits_iff": ("History", "Proof.fits_iff", "{I J H Y I' H' : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']"),
    "history_interval": ("Ranges", "Proof.history_interval", "{I J H Y I' H' : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']"),
    "posterior_match": ("Posterior", "Proof.posterior_match", "{I J H Y I' H' : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']"),
    "recover_costs": ("Recover", "Proof.recover_costs", "{I K J : Type*} [Fintype J] [Fintype I] [Fintype K]"),
    "visible_identification": ("Visible", "Proof.visible_identification", "{I K J Y : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]"),
    "cube_contrast": ("Cube", "Proof.cube_contrast", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "active_iff": ("Cube", "Proof.active_iff", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "edge_survival": ("Design", "Proof.edge_survival", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "adaptive_equivalence": ("Design", "Proof.adaptive_equivalence", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "active_match": ("Design", "Proof.active_match", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "diagonal_recovery": ("Design", "Proof.diagonal_recovery", "{I : Type*} [DecidableEq I] [Fintype I]"),
    "confidence_stability": ("Estimation", "Proof.confidence_stability", ""),
    "triplet_continuity": ("Estimation", "Proof.triplet_continuity", ""),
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
    imports = ["TripletDefs", "HistoryDefs", "DesignDefs", "JointDefs"] if challenge else ["ClockPosterior", "Exceptions", "Alias", "Attribution", "Exposure", "Posterior", "Visible", "Sharp", "Design", "Estimation"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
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
