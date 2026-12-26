#!/usr/bin/env python3
"""Regenerate independent Challenge targets and library-backed Solution wrappers."""
from pathlib import Path
import json, re, sys

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "events_nested": "P C P' C' hp hc",
    "length_is_deleted_residues": "P C h",
    "cost_decomposition": "src dst α β A C hsub",
    "cost_gap": "src dst α β A C ha hsub",
    "exact_optimizer_criterion": "src dst α β A C hsub ha hc",
    "canonical_feasible": "src dst obs",
    "canonical_at_leaf": "src dst obs v hv",
    "canonical_below": "src dst obs A hA hfit",
    "canonical_optimal": "src dst α β obs A ha hc hA hfit",
    "canonical_unique": "src dst α β obs A ha hc hA hfit heq",
    "canonical_root_fixed": "src dst obs A hA hfit r hcover",
    "canonical_unique_with_fixed": "src dst α β obs A ha hc hA hfit heq",
    "uniform_coefficient_bound": "src dst α β v d ha hb hin hout",
    "common_cost_optimal": "src dst obs A d α β ha hb hthreshold hdegree hA hfit",
    "common_cost_unique": "src dst obs A d α β ha hb hthreshold hdegree hA hfit heq",
    "fork_cost_identity": "a b α β side",
    "fork_canonical": "side ht hf",
    "realized_fork_gap": "a b α β γ δ side ht hf",
    "realized_fork_counterexample": "a b α β γ δ side ht hf hfail",
    "threshold_degree": "d hd",
    "common_threshold_failure": "d hd α β hfail",
    "common_threshold_tie": "d hd α β heq",
}


def signatures():
    result = {}
    for path in (ROOT / "AffineDeletion").glob("*.lean"):
        data = path.read_text()
        for match in re.finditer(r"(?m)^theorem\s+(\w+)\b", data):
            start = match.start()
            end = data.index(":= by", start)
            result[match.group(1)] = data[start:end].rstrip()
    assert set(TARGETS) <= set(result)
    return result


def expected():
    sigs = signatures()
    definitions = (ROOT / "AffineDeletion/Defs.lean").read_text()
    environment = """\nnamespace AffineDeletionChallenge
open AffineDeletion
variable {V E : Type*} [Fintype V] [Fintype E]
variable {K L : Type*} [Fintype K] [Fintype L]
"""
    challenge = definitions + environment
    solution = "import AffineDeletion.Fork\n" + environment
    for name, args in TARGETS.items():
        challenge += "\n" + sigs[name] + " := by\n  sorry\n"
        solution += "\n" + sigs[name] + " := by\n  exact AffineDeletion." + name + " " + args + "\n"
    challenge += "\nend AffineDeletionChallenge\n"
    solution += "\nend AffineDeletionChallenge\n"
    audit = "import AffineDeletion.Solution\n\n" + "\n".join(
        "#print axioms AffineDeletionChallenge." + name for name in TARGETS) + "\n"
    comparator = {
        "challenge_module": "AffineDeletion.Challenge",
        "solution_module": "AffineDeletion.Solution",
        "theorem_names": ["AffineDeletionChallenge." + name for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        ROOT / "palomar/AffineDeletion/Challenge.lean": challenge,
        ROOT / "palomar/AffineDeletion/Solution.lean": solution,
        ROOT / "palomar/AffineDeletion/comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    check = "--check" in sys.argv
    for path, content in expected().items():
        if check:
            assert path.read_text() == content, f"stale generated file: {path}"
        else:
            path.write_text(content)
    for path in list((ROOT / "AffineDeletion").glob("*.lean")) + [ROOT / "palomar/AffineDeletion/Solution.lean"]:
        content = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
        content = re.sub(r"--[^\n]*", "", content)
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", content), path
    print(json.dumps({"independent_targets": len(TARGETS), "source_audit": "passed",
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
