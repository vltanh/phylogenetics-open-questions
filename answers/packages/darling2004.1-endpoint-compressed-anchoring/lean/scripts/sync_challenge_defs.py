#!/usr/bin/env python3
"""Generate independent Challenge and complete proof-source Solution replay.

--check is a byte-level synchronization/source-admission audit, not a Lean run.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Core", "Dynamic", "Geometry"]
TARGETS = {
    "valid_endpoints_unique": "Theorem 1 proof: unique endpoints",
    "best_spec": "Theorem 1: attained endpoint maximizer",
    "best_diagonal": "Lemma 2: heavy singleton handling",
    "hasBlock_characterization": "Lemma 2: constant-table feasibility test",
    "inside_hull": "Lemma 2: physical endpoint hull containment",
    "sharp_candidate_count": "Theorem 1: triangular candidate count",
    "retained_score": "Theorem 1: no double counting of retained anchors",
    "compress_feasible": "Theorem 1: dominance replacement",
    "expand_packed": "Theorem 1: score-preserving expansion",
    "exact_score_correspondence": "Theorem 1: exact decision correspondence",
    "exact_optimum": "Theorem 1: attained unrestricted block-cover optimum",
    "endpoint_recurrence": "Theorem 3: longest-chain recurrence",
    "recurrence_unique": "Theorem 3: computed table is exact",
    "preprocessing_loop_count": "Theorem 3: finite loop counts",
    "compact_binary_model": "Theorem 4: interval-clique characterization",
    "samplePoints_bound": "Theorem 4: at most n constraints per genome",
    "coarsening_preserves_threshold": "Section 1: signed-score coarsening argument",
    "threshold_family_equal": "Corollary 5: universal candidate reuse",
    "threshold_optimum_equal": "Corollary 5: unchanged thresholds preserve optimum",
    "threshold_antitone": "Corollary 5: threshold monotonicity",
    "approximation_transfer": "Corollary 5: approximation preservation",
    "per_genome_relaxation": "Section 5: interval-relaxation upper bounds",
}


def body(text: str) -> str:
    return re.sub(r"^import .*\n", "", text, flags=re.M).strip().replace(
        "namespace EndpointAnchoring", "namespace EndpointAnchoringChallenge"
    ).replace("end EndpointAnchoring", "end EndpointAnchoringChallenge") + "\n"


def generated() -> dict[Path, str]:
    source = {name: (ROOT / "EndpointAnchoring" / f"{name}.lean").read_text()
              for name in MODULES}
    proof_source = "\n".join(source.values())
    headers = []
    for name in TARGETS:
        found = re.findall(r"^theorem " + re.escape(name) + r"\b.*? := by\n", proof_source,
                           flags=re.M | re.S)
        assert len(found) == 1, (name, len(found))
        headers.append(found[0].removesuffix(" := by\n") + " := by\n  sorry\n")
    prefix = "import Mathlib\n\n"
    challenge = (prefix + body(source["Defs"]) +
                 "\nnamespace EndpointAnchoringChallenge\nnoncomputable section\n"
                 "open scoped BigOperators\nattribute [local instance] Classical.propDecidable\n\n" +
                 "\n".join(headers) + "\nend\nend EndpointAnchoringChallenge\n")
    solution = prefix + "\n".join(body(source[m]) for m in MODULES)
    comparator = {
        "challenge_module": "EndpointAnchoring.Challenge",
        "solution_module": "EndpointAnchoring.Solution",
        "theorem_names": ["EndpointAnchoringChallenge." + name for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import EndpointAnchoring.Geometry\nimport EndpointAnchoring.Solution\n\n"
    audit += "-- Prepared only; the audit has not been executed.\n"
    for name in TARGETS:
        audit += f"#print axioms EndpointAnchoring.{name}\n"
        audit += f"#print axioms EndpointAnchoringChallenge.{name}\n"
    output = ROOT / "palomar" / "EndpointAnchoring"
    return {
        output / "Challenge.lean": challenge,
        output / "Solution.lean": solution,
        output / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated().items():
        if args.check:
            assert path.read_text() == content, f"Out of sync: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    implementation = list((ROOT / "EndpointAnchoring").glob("*.lean"))
    implementation.append(ROOT / "palomar" / "EndpointAnchoring" / "Solution.lean")
    for path in implementation:
        code = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code), path
    print(f"PASS: {len(TARGETS)} exact target headers, definition/proof replay, no source admissions")
    print("Lean/Comparator/NanoDa were not run.")


if __name__ == "__main__":
    main()
