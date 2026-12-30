"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "CalibratedGap"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "reference_shift": ("Hist", "reference_shift", ""),
    "nonnegativeGap": ("Hist", "nonnegativeGap", ""),
    "histogram_convolution": ("Hist", "histogram_convolution", ""),
    "tableSize": ("Hist", "tableSize", ""),
    "tableWeight": ("Hist", "tableWeight", ""),
    "jointLaw": ("Product", "jointLaw", "{ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]"),
    "compareProduct": ("Product", "compareProduct", "{ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]"),
    "bitProduct": ("Reuse", "bitProduct", "{R : ℕ}"),
    "indicatorCovariance": ("Reuse", "indicatorCovariance", "{Ω : Type} [Fintype Ω] {R : ℕ}"),
    "bank_reuse_variance": ("Reuse", "bank_reuse_variance", ""),
    "pointMassLimit": ("Reuse", "pointMassLimit", "{Ω : Type} [Fintype Ω]"),
    "composite_null_level": ("Level", "composite_null_level", ""),
    "allocatedLevel": ("Level", "allocatedLevel", "{Ω : Type} [Fintype Ω]"),
    "exchangeableLevel": ("Ranks", "exchangeableLevel", "{Ω : Type} [Fintype Ω] {M : ℕ}"),
    "reportTail": ("Reporting", "reportTail", "{Ω G : Type} [Fintype Ω] [Fintype G]"),
    "calibratedReport": ("Reporting", "calibratedReport", "{Ω G : Type} [Fintype Ω] [Fintype G]"),
    "sharpTail": ("Sharp", "sharpTail", "{G : Type} [Fintype G]"),
    "posteriorMarginal": ("Reporting", "posteriorMarginal", "{Ω : Type} [Fintype Ω]"),
    "robustReport": ("Reporting", "robustReport", "{Ω G : Type} [Fintype Ω] [Fintype G]"),
    "kernelMixture": ("Posterior", "kernelMixture", "{Ω G : Type} [Fintype Ω] [Fintype G]"),
    "kernelStationary": ("Posterior", "kernelStationary", "{Ω G : Type} [Fintype Ω] [Fintype G]"),
    "prescribed_kingman_path": ("Kingman", "prescribed_kingman_path", ""),
    "historyLaw": ("Channels", "historyLaw", "{d : ℕ}"),
    "historyBound": ("Channels", "historyBound", "{d : ℕ}"),
    "rewardBound": ("Channels", "rewardBound", "{d : ℕ}"),
    "reportBound": ("Channels", "reportBound", "{d : ℕ}"),
    "finite_channel_tail_polynomial": ("Channels", "finite_channel_tail_polynomial", ""),
    "polyDiff": ("Grid", "polyDiff", "{d : ℕ}"),
    "grid_upper_bound": ("Grid", "grid_upper_bound", ""),
    "gridSandwich": ("Grid", "gridSandwich", "{d : ℕ}"),
    "gridAccuracy": ("Grid", "gridAccuracy", "{d : ℕ}"),
    "priorShift": ("Posterior", "priorShift", "{Ω G : Type} [Fintype Ω] [Fintype G]"),
    "discrepancyGrid": ("Posterior", "discrepancyGrid", "{G : Type} [Fintype G]"),
    "mismatch_gap": ("Triple", "mismatch_gap", ""),
    "triple_monotone": ("Triple", "triple_monotone", "{L : ℕ}"),
    "triple_mean_monotone": ("Triple", "triple_mean_monotone", ""),
    "meanEvidence": ("Triple", "meanEvidence", "{L : ℕ}"),
    "tailEvidence": ("Triple", "tailEvidence", "{L : ℕ}"),
    "uniformOrbit": ("Orbit", "uniformOrbit", ""),
    "tiltLaw": ("Orbit", "tiltLaw", ""),
    "oneTilt": ("Orbit", "oneTilt", ""),
    "tiltComparison": ("Level", "tiltComparison", "{L : ℕ}"),
    "orbit_tilt_tail": ("Level", "orbit_tilt_tail", ""),
    "exact_permutation_level": ("Level", "exact_permutation_level", ""),
    "monte_carlo_permutation_level": ("Ranks", "monte_carlo_permutation_level", ""),
    "singletonReference": ("Singleton", "singletonReference", "{L : ℕ}"),
    "maximalMass": ("Singleton", "maximalMass", "{L : ℕ}"),
    "antiReporter": ("Singleton", "antiReporter", ""),
    "falseSingleton": ("Singleton", "falseSingleton", ""),
    "antiSize": ("Singleton", "antiSize", ""),
    "retention": ("Retention", "retention", "{Ω G : Type} [Fintype Ω] [Fintype G]"),
    "tripleRetain": ("Retention", "tripleRetain", "{Ω : Type} [Fintype Ω]"),
    "starComparison": ("Retention", "starComparison", "{L : ℕ}"),
    "mismatchComparison": ("Retention", "mismatchComparison", "{L : ℕ}"),
    "finiteMgf": ("Concentration", "finiteMgf", "{G : Type} [Fintype G]"),
    "finiteHoeffding": ("Concentration", "finiteHoeffding", "{G : Type} [Fintype G]"),
    "starGap": ("Power", "starGap", "{L : ℕ}"),
    "singletonPower": ("Power", "singletonPower", "{L : ℕ}"),
    "speciesPower": ("Power", "speciesPower", "{L : ℕ}"),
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
    imports = ["CoinDefs", "RankDefs", "PolyDefs", "PowerDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open CalibratedGap",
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
