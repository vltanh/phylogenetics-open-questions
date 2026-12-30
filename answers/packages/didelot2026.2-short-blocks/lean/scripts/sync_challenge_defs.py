"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "ThreeStateBlocks"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Draft"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "forkRows": ("Fork", "forkRows", "{K : Type*} [Field K]"),
    "forkDet": ("Fork", "forkDet", "{K : Type*} [Field K]"),
    "stationaryFork": ("Fork", "stationaryFork", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "stationary_and_lumping": ("Rational", "stationary_and_lumping", ""),
    "projectWord": ("Fork", "projectWord", "{K : Type*} [Field K]"),
    "equalEmissions": ("Fork", "equalEmissions", "{K : Type*} [Field K]"),
    "collapse_equal_emissions": ("Rational", "collapse_equal_emissions", ""),
    "increasing": ("Source", "increasing", ""),
    "sourceValidity": ("Source", "sourceValidity", ""),
    "decodeSource": ("Source", "decodeSource", ""),
    "realize": ("Source", "realize", ""),
    "runKernel": ("Endpoint", "runKernel", "{n : ℕ}"),
    "letterProbability": ("Endpoint", "letterProbability", "{n : ℕ}"),
    "nestedSource": ("Endpoint", "nestedSource", ""),
    "priorRatio": ("Endpoint", "priorRatio", "{ι κ : Type*} [Fintype ι] [Fintype κ]"),
    "tagStationary": ("Origin", "tagStationary", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "mergeTags": ("Origin", "mergeTags", "{K : Type*} [Field K]"),
    "tagLikelihood": ("Origin", "tagLikelihood", "{K : Type*} [Field K]"),
    "calibratedRate": ("Origin", "calibratedRate", "{K : Type*} [Field K]"),
    "anyFraction": ("Origin", "anyFraction", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "calibrationBands": ("Calibration", "calibrationBands", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "originBounds": ("Calibration", "originBounds", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "posteriorContrast": ("Calibration", "posteriorContrast", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "independentMoments": ("Interpolation", "independentMoments", "{K : Type*} [Field K]"),
    "independentDistinct": ("Interpolation", "independentDistinct", "{K : Type*} [Field K]"),
    "conditional_block_full_rank": ("Rational", "conditional_block_full_rank", ""),
    "independentPairs": ("Interpolation", "independentPairs", "{K : Type*} [Field K]"),
    "futurePairs": ("Blocks", "futurePairs", "{K : Type*} [Field K]"),
    "splitBlock": ("Blocks", "splitBlock", "{K : Type*} [Field K] {n : ℕ}"),
    "rankBound": ("Blocks", "rankBound", "{K : Type*} [Field K] {n : ℕ}"),
    "reverseKernel": ("Blocks", "reverseKernel", "{K : Type*} [Field K] {n : ℕ}"),
    "stationaryBlock": ("Blocks", "stationaryBlock", "{K : Type*} [Field K] {n : ℕ}"),
    "rankCriterion": ("Blocks", "rankCriterion", "{K : Type*} [Field K]"),
    "rankDistinct": ("Blocks", "rankDistinct", "{K : Type*} [Field K]"),
    "four_symbols_detect_order": ("Rational", "four_symbols_detect_order", ""),
    "rankFork": ("ForkRank", "rankFork", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "observable": ("Observe", "observable", "{K : Type*} [Field K] {n : ℕ} {m : ℕ}"),
    "fromProbes": ("Observe", "fromProbes", "{K : Type*} [Field K] {n : ℕ} {m : ℕ}"),
    "transitionFrame": ("Frame", "transitionFrame", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "productFrame": ("Frame", "productFrame", "{K : Type*} [Field K]"),
    "covarianceModes": ("Frame", "covarianceModes", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "two_covariance_modes": ("Rational", "two_covariance_modes", ""),
    "pairedMoment": ("Moments", "pairedMoment", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "tripleMoment": ("Moments", "tripleMoment", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "fourthMoment": ("Moments", "fourthMoment", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "statsFour": ("Stats", "statsFour", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "statsFive": ("Stats", "statsFive", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "singularProjection": ("Singular", "singularProjection", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "singularBinary": ("Order", "singularBinary", ""),
    "orderExact": ("Order", "orderExact", ""),
    "singularAlias": ("Order", "singularAlias", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "reproduceTriple": ("Reduced", "reproduceTriple", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "tripleRange": ("Mimic", "tripleRange", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "tripleMimic": ("Mimic", "tripleMimic", ""),
    "positiveMimic": ("Mimic", "positiveMimic", ""),
    "three_symbols_sharp": ("Rational", "three_symbols_sharp", ""),
    "orderedSharp": ("Sharp", "orderedSharp", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "zeroContrast": ("Modes", "zeroContrast", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "identifyModes": ("Modes", "identifyModes", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "identifyBalanced": ("Invert", "identifyBalanced", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "identifyParams": ("Invert", "identifyParams", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "balancedFour": ("Invert", "balancedFour", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "fiveIdentify": ("Invert", "fiveIdentify", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "five_symbols_identify": ("Rational", "five_symbols_identify", ""),
    "fiveOrdered": ("Known", "fiveOrdered", ""),
    "fiveSharp": ("Sharp", "fiveSharp", ""),
    "centerIdentity": ("Known", "centerIdentity", "{K : Type*} [Field K]"),
    "knownCenter": ("Known", "knownCenter", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "knownSharp": ("Known", "knownSharp", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "branchFive": ("Source", "branchFive", ""),
    "branchFour": ("Source", "branchFour", ""),
    "calibratedFive": ("Origin", "calibratedFive", "{K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "sourceOrigins": ("Calibration", "sourceOrigins", ""),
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
    imports = ["ModelDefs", "SourceDefs", "OriginDefs", "ReducedDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open ThreeStateBlocks",
            "open Finset", "open scoped Classical Matrix BigOperators", ""]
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
