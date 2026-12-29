"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "ThreeBlob"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "concrete_binary_network": ("Triangle", "concrete_binary_network", ""),
    "concrete_three_blob": ("Triangle", "concrete_three_blob", ""),
    "actual_switching_edges": ("Triangle", "actual_switching_edges", ""),
    "switching_reduction": ("Triangle", "switching_reduction", ""),
    "grafted_switching": ("Triangle", "grafted_switching", ""),
    "triangle_law_eq_atom": ("Triangle", "triangle_law_eq_atom", ""),
    "mixture_contraction": ("Triangle", "mixture_contraction", ""),
    "no_topological_detector": ("Triangle", "no_topological_detector", ""),
    "three_port_cut_enumeration": ("Triangle", "three_port_cut_enumeration", ""),
    "three_port_cut_absorption": ("Triangle", "three_port_cut_absorption", ""),
    "lifted_three_port_absorption": ("Triangle", "lifted_three_port_absorption", ""),
    "fork_exists": ("Fork", "Network.fork_exists", "{V E : Type*}"),
    "closed_of_dominates": ("Fork", "Network.closed_of_dominates", "{V E : Type*} {N : Network V E} {v : V}"),
    "star_iff": ("Cuts", "Network.star_iff", "{V E : Type*}"),
    "move_of_not_star": ("Exchange", "Network.move_of_not_star", "{V E : Type*} {N : Network V E}"),
    "arm_disjoint": ("Exchange", "Network.arm_disjoint", "{V E : Type*} {N : Network V E} {i j : Port} {s : V → Bool}"),
    "locality": ("Support", "Network.locality", "{V E : Type*} {N : Network V E}"),
    "recombine": ("Support", "Network.recombine", "{V E : Type*} {N : Network V E}"),
    "no_movement": ("Obstruction", "Network.no_movement", "{V E : Type*} {N : Network V E} {i j : Port} {e : E}"),
    "star_of_unique_parents": ("Obstruction", "Network.star_of_unique_parents", "{V E : Type*}"),
    "triangle_moves": ("Obstruction", "triangle_moves", ""),
    "distinct_status": ("Obstruction", "distinct_status", ""),
    "core_edges": ("Obstruction", "core_edges", ""),
    "core_collapse": ("Obstruction", "core_collapse", ""),
    "all_quartets": ("Obstruction", "all_quartets", ""),
    "no_cf_detector": ("Obstruction", "no_cf_detector", ""),
    "tripod_arm_recovery": ("Triangle", "tripod_arm_recovery", ""),
    "distance_eq": ("Exchange", "Network.distance_eq", "{V E : Type*} {i j : Port}"),
    "distance_recovery": ("Exchange", "Network.distance_recovery", "{V E : Type*}"),
    "two_state_covariance": ("Triangle", "two_state_covariance", ""),
    "metric_covariance_formula": ("Triangle", "metric_covariance_formula", ""),
    "metric_covariance_negative": ("Triangle", "metric_covariance_negative", ""),
    "metric_covariance_zero_iff": ("Triangle", "metric_covariance_zero_iff", ""),
    "decorated_covariance_formula": ("Triangle", "decorated_covariance_formula", ""),
    "independent_noise_covariance_zero": ("Triangle", "independent_noise_covariance_zero", ""),
    "decorated_independent_covariance": ("Triangle", "decorated_independent_covariance", ""),
    "decorated_covariance_negative_iff": ("Triangle", "decorated_covariance_negative_iff", ""),
    "observable": ("Support", "Network.observable", "{V E : Type*} [Fintype E]"),
    "support_range": ("Support", "Network.support_range", "{V E : Type*} [Fintype E] [Fintype V] {w : (V → Bool) → ℝ}"),
    "triangle_rows": ("Tripod", "triangle_rows", ""),
    "triangle_lengths": ("Tripod", "triangle_lengths", ""),
    "triangle_signal": ("Tripod", "triangle_signal", ""),
    "triangle_pointwise": ("Tripod", "triangle_pointwise", ""),
    "rectangular_of_star": ("Support", "Network.rectangular_of_star", "{V E : Type*} {N : Network V E} [Fintype E]"),
    "arms_relabel": ("Support", "Network.arms_relabel", "{V E : Type*} {N : Network V E} {i j : Port} [Fintype E] {l : E → ℝ}"),
    "detects": ("Support", "Network.detects", "{V E : Type*} [Fintype E] {l : E → ℝ} [Fintype V] {w : (V → Bool) → ℝ}"),
    "section_null": ("Section", "Network.section_null", ""),
    "move_length": ("Section", "Network.move_length", "{V E : Type*} [Fintype E] {e : E}"),
    "generic_projection": ("Identification", "Network.generic_projection", "{V E : Type*} [Fintype V] [Fintype E]"),
    "generic_lengths": ("Identification", "Network.generic_lengths", "{V E : Type*} [Fintype V] [Fintype E]"),
    "metric_identification": ("Identification", "Network.metric_identification", "{V E : Type*} [Fintype V] [Fintype E]"),
    "switching_positive": ("Identification", "Network.switching_positive", "{V : Type*} [Fintype V]"),
    "switching_normalized": ("Identification", "Network.switching_normalized", "{V : Type*} [Fintype V]"),
    "dt_identification": ("Identification", "Network.dt_identification", "{V E : Type*} [Fintype V] [Fintype E]"),
    "product_covariance": ("Independence", "Network.product_covariance", "{V : Type*} {i j : Port} [Fintype V]"),
    "star_covariance": ("Independence", "Network.star_covariance", "{V E : Type*} {N : Network V E} {i j : Port} [Fintype V]"),
    "covariance_expand": ("Covariance", "Network.covariance_expand", ""),
    "finite_roots": ("Covariance", "Network.finite_roots", ""),
    "covariance_detects": ("Covariance", "Network.covariance_detects", "{V E : Type*} {N : Network V E} {i j : Port} [Fintype V] [Fintype E] {w : (V → Bool) → ℝ} {e : E}"),
    "covariance_identification": ("Covariance", "Network.covariance_identification", "{V E : Type*} [Fintype V] [Fintype E]"),
    "switching_covariance_polynomial": ("Triangle", "switching_covariance_polynomial", ""),
    "polynomial_exception_proper": ("Triangle", "polynomial_exception_proper", ""),
    "network_polynomial": ("Channels", "Network.network_polynomial", "{V E : Type*}"),
    "nonzero_polynomial": ("Channels", "Network.nonzero_polynomial", "{V E : Type*} {N : Network V E}"),
    "avoid_sum": ("Bounds", "Network.avoid_sum", "{Ω : Type*} [Fintype Ω]"),
    "coupon_bound": ("Bounds", "Network.coupon_bound", "{V E : Type*} {N : Network V E} [Fintype E] [Fintype V] {l : E → ℝ} {w : (V → Bool) → ℝ}"),
    "witness_bound": ("Bounds", "Network.witness_bound", "{V E : Type*} {N : Network V E} {i j : Port} [Fintype E] [Fintype V] {l : E → ℝ} {w : (V → Bool) → ℝ}"),
    "support_consistent": ("Bounds", "Network.support_consistent", "{V E : Type*} {N : Network V E} [Fintype E] [Fintype V] {l : E → ℝ} {w : (V → Bool) → ℝ}"),
    "inference": ("Channels", "Network.inference", "{V E : Type*}"),
    "simultaneous": ("Channels", "Network.simultaneous", ""),
    "cartesian_iff": ("Program", "cartesian_iff", ""),
    "program_identifies": ("Program", "program_identifies", ""),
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
                assert imp in {"Mathlib"} or imp.endswith("Defs"), imp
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
    imports = ["TopologyDefs","SampleDefs","TestDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open ThreeBlob ThreeBlob.Network",
            "open Finset Filter Topology MeasureTheory", "open scoped Classical", ""]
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
