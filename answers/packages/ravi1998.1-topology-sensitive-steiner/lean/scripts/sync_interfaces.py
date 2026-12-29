#!/usr/bin/env python3
"""Generate/check independent Palomar interfaces, without invoking Lean.

The Challenge imports Mathlib only. Its finite-law and tree definitions are copied
verbatim from canonical source, and its theorem signatures are copied verbatim
from the proofs. The Solution imports the canonical proof library and has the
same signatures.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "palomar" / "SteinerTopology"
TARGETS = [
    ("Support", "sample_rep_mem", "Tree", "ℓ M t z hz", "Lemma 2.1: representative support"),
    ("Support", "representative_injective", "Tree", "hdis z hz", "Lemma 2.1: distinct leaf occurrences"),
    ("Support", "sample_admissible", "Tree", "ℓ M p t hu hp z hz", "Lemma 2.1: literal candidate labels"),
    ("Main", "sample_bound", "Tree", "ℓ M p hM t hu hp a b ha hb", "Lemma 2.2: boundary-potential induction"),
    ("Main", "exists_candidate_bound", "Tree", "ℓ M p hM t hu hp", "Theorem 1.1: actual candidate witness"),
    ("Main", "algorithm_bound", "Tree", "ℓ M p hM t hu hp", "Theorem 1.1: weighted candidate optimum"),
    ("Main", "algorithm_ratio", "Tree", "ℓ M p hM t hu hp R hcap", "Theorem 1.1: coefficient certificate"),
    ("Main", "root_degree_range_ratio", "Tree", "ℓ M p d hd hM t hu hp hmin", "Corollary 3.1: nonregular degree range, root exempt"),
    ("Main", "path_coefficient_envelope", "", "d hd ds hds", "Corollary 3.2: finite-depth envelope"),
    ("Main", "pathCoefficient_replicate", "", "d h hd", "Corollary 3.2: equality for a constant degree path"),
    ("Edge", "edge_candidate_bound", "Tree", "ℓ M p hp hM left right hl hr hdis hpl hpr", "Theorem 3.3: original-edge witness"),
    ("Edge", "edge_algorithm_ratio", "Tree", "ℓ M p hp hM left right hl hr hdis hpl hpr R hR hcl hcr", "Theorem 3.3: original-edge ratio"),
    ('Edge', 'adaptiveFactor_lt_two', 'Tree', 'p t a b hb', 'Theorem 4.2, strict factor bound'),
    ('Edge', 'leaf_estimate', 'Tree', 'n O o y r c b hb', 'Lemma 4.1, nearest representative'),
    ('Edge', 'adaptive_witness', 'Tree', 'ℓ M p hM t hu a b ha hb', 'Theorem 4.2, boundary potential'),
    ('Edge', 'adaptive_candidate_bound', 'Tree', 'ℓ M p hM t hu', 'Theorem 4.2, admissible labeling'),
    ('Edge', 'adaptive_algorithm_bound', 'Tree', 'ℓ M p hM t hu', 'Theorem 4.2, weighted cost'),
    ('Edge', 'adaptive_algorithm_ratio', 'Tree', 'ℓ M p hM t hu', 'Theorem 4.2, rooted ratio'),
    ('Edge', 'adaptive_edge_candidate', 'Tree', 'ℓ M p hM left right hl hr hdis', 'Corollary 4.3, edge witness'),
    ('Edge', 'adaptive_edge_bound', 'Tree', 'ℓ M p hM left right hl hr hdis', 'Corollary 4.3, weighted cost'),
    ('Edge', 'adaptive_edge_guarantee', 'Tree', 'ℓ M p hM left right hl hr hdis', 'Corollary 4.3, original edge ratio'),
    ('Edge', 'fan_gap', 'Tree', 'n hn', 'Example in Section 5, comparison with leaf factor'),
]


def signature(module: str, name: str) -> str:
    text = (ROOT / "SteinerTopology" / f"{module}.lean").read_text()
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    if match is None:
        raise ValueError(f"missing canonical theorem {module}.{name}")
    end = text.index(":=", match.start())
    return text[match.start():end].rstrip()


def definitions() -> str:
    law = (ROOT / "SteinerTopology" / "FiniteLaw.lean").read_text()
    law = law.removeprefix("import Mathlib\n")
    law = law[:law.index("@[simp] theorem")].rstrip()
    defs = (ROOT / "SteinerTopology" / "Defs.lean").read_text()
    defs = defs.removeprefix("import SteinerTopology.FiniteLaw\n").strip()
    return law + "\n\nend Law\nend SteinerTopology\n\n" + defs


def interface(solution: bool) -> str:
    if solution:
        text = "import SteinerTopology.Edge\n\n"
        text += "/-! Proofs of the Challenge statements.\n"
        text += "-/\n\n"
    else:
        text = "import Mathlib\n\n"
        text += "/-! Independent Palomar challenge: only Mathlib is imported.\n"
        text += "Each `sorry` below is a deliberate challenge placeholder. -/\n\n"
        text += "-- BEGIN SHARED DEFINITIONS\n" + definitions()
        text += "\n-- END SHARED DEFINITIONS\n\n"
    text += "namespace SteinerTopologyChallenge\n\n"
    text += "open SteinerTopology SteinerTopology.Tree\n\n"
    text += "universe u v\n"
    text += "variable {L : Type u} {X : Type v} [DecidableEq L] [PseudoMetricSpace X]\n"
    text += "variable (ℓ : L → X) (M : Finset L → X)\n\n"
    for module, name, namespace, arguments, source in TARGETS:
        text += f"/-- {source}. -/\n" + signature(module, name) + " := by\n"
        if solution:
            qualified = "SteinerTopology." + (namespace + "." if namespace else "") + name
            text += f"  exact {qualified} {arguments}\n\n"
        else:
            text += "  sorry\n\n"
    return text + "end SteinerTopologyChallenge\n"


def audit() -> str:
    text = "import SteinerTopology.Solution\n\n"
    text += "/-! Kernel axiom audit. -/\n\n"
    for _, name, namespace, _, _ in TARGETS:
        qualified = "SteinerTopology." + (namespace + "." if namespace else "") + name
        text += f"#print axioms {qualified}\n"
        text += f"#print axioms SteinerTopologyChallenge.{name}\n"
    return text


def products() -> dict[Path, str]:
    comparator = {
        "challenge_module": "SteinerTopology.Challenge",
        "solution_module": "SteinerTopology.Solution",
        "theorem_names": [f"SteinerTopologyChallenge.{name}" for _, name, *_ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        PACKAGE / "Challenge.lean": interface(False),
        PACKAGE / "Solution.lean": interface(True),
        PACKAGE / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in products().items():
        if args.check:
            assert path.exists() and path.read_text() == expected, f"stale interface: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    canonical = list((ROOT / "SteinerTopology").glob("*.lean"))
    canonical.append(PACKAGE / "Solution.lean")
    for path in canonical:
        source = path.read_text()
        code = re.sub(r"/\-.*?\-/", "", source, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b|sorryAx", code), path
    challenge = (PACKAGE / "Challenge.lean").read_text()
    assert re.findall(r"(?m)^import .*$", challenge) == ["import Mathlib"]
    assert challenge.count("  sorry\n") == len(TARGETS)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert manifest["name"] == "SteinerTopology"
    print(json.dumps({"status": "PASS", "mode": "check" if args.check else "generate",
        "targets": len(TARGETS), "proof_admissions": 0,
        "challenge_placeholders": len(TARGETS), "shared_definitions": "exact",
        "signatures": "exact"}, indent=2))


if __name__ == "__main__":
    main()
