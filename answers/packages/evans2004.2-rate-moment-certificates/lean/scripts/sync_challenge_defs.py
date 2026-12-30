"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "RateMoment"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "tripod_iff": ("Tripod", "tripod_iff", "{ι κ : Type*} [Fintype ι] [Fintype κ]"),
    "law_tripod_iff": ("Laws", "law_tripod_iff", "{μ ν : Measure ℝ} {d : ℕ}"),
    "clock_comparison": ("Tripod", "clock_comparison", "{ι κ : Type*} [Fintype ι] [Fintype κ]"),
    "law_clock_comparison": ("Laws", "law_clock_comparison", "{μ ν : Measure ℝ} {d : ℕ}"),
    "signed_moment": ("Masks", "signed_moment", "{J : Type*} [Fintype J] [DecidableEq J]"),
    "response_off": ("Masks", "response_off", "{J : Type*} [Fintype J] [DecidableEq J]"),
    "response_nonzero": ("Masks", "response_nonzero", "{J : Type*} [Fintype J] [DecidableEq J]"),
    "transform_neighborhood": ("Local", "transform_neighborhood", ""),
    "tripod_neighborhood": ("Local", "tripod_neighborhood", ""),
    "identified_iff": ("Features", "identified_iff", ""),
    "identified_capped_iff": ("Features", "identified_capped_iff", ""),
    "identified_laws_iff": ("Laws", "identified_laws_iff", ""),
    "laplace_feature_iff": ("Features", "laplace_feature_iff", ""),
    "correlation_lower": ("Bounds", "correlation_lower", "{ι : Type*} [Fintype ι]"),
    "slope_lower": ("Bounds", "slope_lower", "{ι : Type*} [Fintype ι]"),
    "correlation_upper": ("Bounds", "correlation_upper", "{ι : Type*} [Fintype ι]"),
    "correlation_upper_strict": ("Bounds", "correlation_upper_strict", "{ι : Type*} [Fintype ι]"),
    "strict_lower": ("Sharp", "strict_lower", ""),
    "clock_identified_iff": ("Local", "clock_identified_iff", ""),
    "law_clock_iff": ("Laws", "law_clock_iff", ""),
    "cap_one_dirac": ("PointMass", "cap_one_dirac", "{μ : Measure ℝ} {d : ℕ} {fin : Bool}"),
    "point_mass_iff": ("PointMass", "point_mass_iff", "{μ : Measure ℝ} {d : ℕ} {u : ℝ}"),
    "point_mass_recovery": ("PointMass", "point_mass_recovery", "{μ ν : Measure ℝ} {d : ℕ} {u t : ℝ}"),
    "edge_identified_iff": ("EdgeClasses", "edge_identified_iff", "{Y : Type*}"),
    "separating_pair": ("ProbePair", "separating_pair", ""),
    "bridge_pair": ("ProbePair", "bridge_pair", ""),
    "smoothed_identification": ("Smoothing", "smoothed_identification", "{Y : Type*}"),
    "statistic_identified_iff": ("Statistics", "statistic_identified_iff", "{Y : Type*}"),
    "constant_rate_identified": ("Discontinuity", "constant_rate_identified", ""),
    "constant_rate_witness": ("Discontinuity", "constant_rate_witness", ""),
    "constant_rate_discontinuous": ("Discontinuity", "constant_rate_discontinuous", ""),
    "strict_transform_pair": ("TransformPair", "strict_transform_pair", ""),
    "realize_transform_pair": ("TransformPair", "realize_transform_pair", ""),
    "arbitrary_statistic_iff": ("AllStatistics", "arbitrary_statistic_iff", "{Y : Type*}"),
    "attainable_iff": ("Main", "attainable_iff", ""),
    "positive_attainable_iff": ("Main", "positive_attainable_iff", ""),
    "moment_one_iff": ("Main", "moment_one_iff", ""),
    "attainable_mono": ("Main", "attainable_mono", ""),
    "exact_second_iff": ("Sharp", "exact_second_iff", ""),
    "two_rates": ("Sharp", "two_rates", ""),
    "inverse_level_interval": ("InverseLevel", "inverse_level_interval", ""),
    "length_region_iff": ("Main", "length_region_iff", ""),
    "positive_length_iff": ("Sharp", "positive_length_iff", ""),
    "noisy_attainable_iff": ("Main", "noisy_attainable_iff", ""),
    "inverse_error_bound": ("Bounds", "inverse_error_bound", "{ι : Type*} [Fintype ι]"),
    "optimal_local_condition": ("Main", "optimal_local_condition", ""),
    "inverse_error_with_law_mismatch": ("Main", "inverse_error_with_law_mismatch", "{ι κ : Type*} [Fintype ι] [Fintype κ]"),
    "binary_contrast_valid": ("Main", "binary_contrast_valid", "{ι : Type*} [Fintype ι]"),
    "arbitrarily_close_readouts": ("Main", "arbitrarily_close_readouts", ""),
    "positive_close_readouts": ("Sharp", "positive_close_readouts", ""),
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
    imports = ["StatisticDefs", "GridDefs"] if challenge else ["AllStatistics", "InverseLevel"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open RateMoment",
            "open Set MeasureTheory Filter Topology", "open scoped Classical", ""]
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
