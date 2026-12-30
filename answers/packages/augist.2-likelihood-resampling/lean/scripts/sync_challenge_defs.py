"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "AugistLikelihood"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "deathTransitionIntegral": ("Integral", "deathTransitionIntegral", ""),
    "termBounds": ("Counts", "termBounds", ""),
    "countRecursion": ("Counts", "countRecursion", ""),
    "countDiagonal": ("Counts", "countDiagonal", ""),
    "countRational": ("Counts", "countRational", ""),
    "countStochastic": ("Endpoint", "countStochastic", ""),
    "rootCount": ("Endpoint", "rootCount", ""),
    "branchConfigurationMass": ("History", "branchConfigurationMass", ""),
    "mergeCard": ("History", "mergeCard", "{N : Type*} [DecidableEq N]"),
    "pathCard": ("History", "pathCard", "{N : Type*} [DecidableEq N]"),
    "pathRange": ("History", "pathRange", "{N : Type*} [DecidableEq N]"),
    "pathExpansion": ("History", "pathExpansion", "{N : Type*} [DecidableEq N] [Fintype N]"),
    "forwardHistory": ("History", "forwardHistory", "{N : Type*} [DecidableEq N] [Fintype N]"),
    "branchValue": ("Species", "branchValue", "{N : Type*} [DecidableEq N]"),
    "rootHistory": ("Species", "rootHistory", "{N : Type*} [DecidableEq N]"),
    "branchRange": ("Species", "branchRange", "{N : Type*} [DecidableEq N]"),
    "geneRange": ("Species", "geneRange", "{N : Type*} [DecidableEq N]"),
    "branchExpansion": ("Species", "branchExpansion", "{N : Type*} [DecidableEq N] [Fintype N]"),
    "speciesTable": ("Species", "speciesTable", "{N : Type*} [DecidableEq N] [Fintype N]"),
    "speciesRoot": ("Species", "speciesRoot", "{N : Type*} [DecidableEq N] [Fintype N]"),
    "topologyRational": ("Rational", "topologyRational", "{N : Type*} [DecidableEq N]"),
    "tripletScore": ("Triplet", "tripletScore", ""),
    "normalizeProduct": ("Projective", "normalizeProduct", ""),
    "scaleWinners": ("Projective", "scaleWinners", "{C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T]"),
    "topologyTieMass": ("Projective", "topologyTieMass", ""),
    "minimalState": ("Minimal", "minimalState", "{C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]"),
    "expectRegroup": ("Convolution", "expectRegroup", "{C : Type*}"),
    "expectProduct": ("Convolution", "expectProduct", "{C : Type*}"),
    "groupedReplicateLaw": ("Convolution", "groupedReplicateLaw", ""),
    "replicateLaw": ("Convolution", "replicateLaw", "{C : Type*} [Fintype C] [Nonempty C] {G : Type*} [Fintype G]"),
    "replicateMass": ("Convolution", "replicateMass", "{C : Type*} [Fintype C] [Nonempty C] {G : Type*} [Fintype G]"),
    "reportedMass": ("Winner", "reportedMass", "{C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T] [Fintype T]"),
    "winnerLaw": ("Winner", "winnerLaw", "{C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T] {G : Type*} [Fintype G]"),
    "winnerMass": ("Winner", "winnerMass", "{C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T] [Fintype T] {G : Type*} [Fintype G]"),
    "majorityCompatible": ("Winner", "majorityCompatible", ""),
    "interimIdentity": ("Winner", "interimIdentity", ""),
    "admissibleMixture": ("Coupling", "admissibleMixture", "{Ω I : Type*} [Fintype Ω]"),
    "attainedInterval": ("Coupling", "attainedInterval", "{Ω I : Type*} [Fintype Ω]"),
    "dualBounds": ("Coupling", "dualBounds", "{Ω I : Type*} [Fintype Ω] [Fintype I]"),
    "majorityVote": ("Votes", "majorityVote", ""),
    "coupledMarginals": ("Votes", "coupledMarginals", ""),
    "independentMajority": ("Votes", "independentMajority", ""),
    "layerWitness": ("Votes", "layerWitness", ""),
    "sharpMajority": ("Votes", "sharpMajority", ""),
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
    imports = ["TripletDefs", "DrawDefs", "CouplingDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open AugistLikelihood",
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
