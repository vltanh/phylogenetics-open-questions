#!/usr/bin/env python3
"""Synchronize independent Palomar statements and metadata; never run Lean."""
import json
from pathlib import Path
import re
import yaml

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/CertifiedSampling"
REF = ROOT.parent / "fischer2025-perfect.3-fixing-taxon-extremum/lean"

GENERAL = "variable {A : Type*} {S : Finset A} (hS : S.Nonempty) (V : A → Point)\n"
CURVE = "variable {S : Finset ℝ} (hS : S.Nonempty)\n"
DYNAMIC = "variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}\n"
TARGETS = [
    ("projection_exact", "Section 2: standard residuated projection reproved without an oracle", GENERAL, "hS V x"),
    ("curve_distance", "Theorem 1: exact cyclic residual including doubled exterior tails", CURVE, "hS t"),
    ("curve_membership", "Theorem 1: curve point is in the selected hull exactly when selected", CURVE, "hS t"),
    ("loss_zero_iff", "Theorem 2: weighted zero-loss characterization", "", "D S hS w hw"),
    ("omission_bound", "Theorem 2: quantitative lower bound for every selected subset", "", "D S hS δ hsep"),
    ("enclosing_representation", "Theorem 2: explicit enclosing triangle for the entire parameter interval", "", "hat htb"),
    ("enclosing_strict", "Theorems 2-3: the three synthetic vertices preserve strict order", "", "hab hb i"),
    ("caterpillar_ultrametric", "Section 3: actual four-taxon ultrametric inequalities", "", "x h"),
    ("repeat_distance", "Equation (7): duplication preserves tropical distance", "", "x y"),
    ("repeat_combination", "Equation (7): duplication commutes with tropical combinations", "", "S hS V λ c"),
    ("ordered_enclosing_representation", "Theorem 3: pointwise containment from computed bounds", "", "x hlower hgap hupper hroot"),
    ("fixed_topology_triangle", "Theorem 3: exact triangle for an arbitrary finite strict-topology sample", "", "U hstrict hroot"),
    ("unrestricted_zero_fit", "Theorem 2: the synthetic triangle has zero original projection loss", "", "D hD w"),
    ("residual_insert_right", "Lemma 4: pointwise exact insertion identity", CURVE, "hS hb t"),
    ("prefix_insert_right", "Lemma 4: weighted exact insertion identity", CURVE, "hS D w hb"),
    ("prefix_singleton", "Lemma 4: singleton prefix is the doubled left tail", "", "D w s"),
    ("trace_selection", "Theorem 5: every selected path is an actual subset with the same loss", DYNAMIC, "hx p"),
    ("selection_trace", "Theorem 5: every nonempty candidate subset is represented", DYNAMIC, "hx S hS hsub"),
    ("bellman_lower", "Theorem 5: certificate lower bound for every feasible path", DYNAMIC, "hB p"),
    ("bellman_attained", "Theorem 5: equality predecessor gives an attaining path", DYNAMIC, "hB q hq j hj"),
    ("certified_row_optimum", "Theorem 5: exact minimum and attainment for the original weighted loss", DYNAMIC, "hx hB k hk v hfinal"),
]


def main():
    source = "\n".join(p.read_text() for p in sorted((LEAN / "CertifiedSampling").glob("*.lean")))
    signatures = {}
    for name, _, _, _ in TARGETS:
        match = re.search(r"^theorem " + name + r"\b", source, re.M)
        assert match, name
        signatures[name] = source[match.start():source.index(":=", match.end())].rstrip()
    definitions = (LEAN / "CertifiedSampling/Defs.lean").read_text()
    challenge = definitions + "\nnamespace CertifiedSamplingChallenge\nopen CertifiedSampling\n\n"
    solution = "import CertifiedSampling.Dynamic\n\nnamespace CertifiedSamplingChallenge\nopen CertifiedSampling\n\n"
    for name, label, context, arguments in TARGETS:
        heading = f"section\n{context}\n/-- {label}. Source-reviewed uncompiled draft. -/\n"
        challenge += heading + signatures[name] + " := by\n  sorry\n\nend\n\n"
        solution += heading + signatures[name] + f" := by\n  exact CertifiedSampling.{name} {arguments}\n\nend\n\n"
    challenge += "end CertifiedSamplingChallenge\n"
    solution += "end CertifiedSamplingChallenge\n"
    PAL.mkdir(parents=True, exist_ok=True)
    (PAL / "Challenge.lean").write_text(challenge)
    (PAL / "Solution.lean").write_text(solution)
    names = ["CertifiedSamplingChallenge."+row[0] for row in TARGETS]
    (PAL / "comparator.json").write_text(json.dumps({
        "challenge_module": "CertifiedSampling.Challenge",
        "solution_module": "CertifiedSampling.Solution",
        "theorem_names": names, "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }, indent=2)+"\n")
    (LEAN / "scripts/Audit.lean").write_text(
        "import CertifiedSampling.Solution\n\n-- Prepared, not executed.\n"+
        "\n".join("#print axioms "+name for name in names)+"\n")
    (LEAN / "lakefile.toml").write_text('''name = "CertifiedSampling"
version = "0.1.0"
keywords = ["math"]
defaultTargets = ["CertifiedSampling", "Palomar"]

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.37.0-rc1"

[[lean_lib]]
name = "CertifiedSampling"
globs = ["CertifiedSampling.+"]

[[lean_lib]]
name = "Palomar"
srcDir = "palomar"
roots = ["CertifiedSampling.Challenge", "CertifiedSampling.Solution"]
''')
    (LEAN / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
    manifest_path = LEAN / "lake-manifest.json"
    manifest = json.loads((manifest_path if manifest_path.exists() else REF / "lake-manifest.json").read_text())
    manifest["name"] = "CertifiedSampling"
    manifest_path.write_text(json.dumps(manifest, indent=2)+"\n")
    (LEAN / ".gitignore").write_text(".lake/\n")
    (ROOT / ".gitignore").write_text(".lake/\n__pycache__/\n*.aux\n*.log\n*.out\n*.toc\n")
    metadata = {
        "version": "v0.4",
        "project": {
            "name": "Sampling-domain barriers and certified fitting for tropical principal polytopes",
            "description": "Exact cyclic tropical-regression residual, all-k observed-row support obstruction, constructive zero-error fitting for a fixed four-leaf caterpillar topology, and Bellman certificates for optimal observed-row fitting.",
            "authors": ["The-Anh Vu-Le"], "license": "Apache-2.0",
            "responsible_maintainers": ["The-Anh Vu-Le"],
        },
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["math.CO", "math.OC", "q-bio.PE"], "msc2020": ["14T15", "90C39", "92D15"]},
        "sources": [
            {"title": "Sampling-domain barriers and certified fitting for tropical principal polytopes",
             "authors": ["The-Anh Vu-Le"], "type": "original-proof",
             "location": "https://github.com/vltanh/phylogenetics-open-questions/tree/research/yoshida2019-3-certified-sampling-20261129/yoshida2019.3-certified-sampling",
             "relationship": "other",
             "note": "Accompanying docs/paper.tex and PDF. Partial result for catalogue question yoshida2019.3; source-reviewed uncompiled draft."},
            {"title": "Tropical Principal Component Analysis and Its Application to Phylogenetics",
             "authors": ["Ruriko Yoshida", "Leon Zhang", "Xu Zhang"], "type": "article",
             "id": "doi:10.1007/s11538-018-0493-4", "relationship": "background",
             "author_endorsement": "not-contacted",
             "location": "Section 7, p. 596; arXiv:1710.02682v2 Algorithm 4.4 and Equation (2)",
             "note": "Original observed-row polytope sampler and projection formula. The standard nearest-point proof is reconstructed explicitly."},
            {"title": "Estimating Tropical Principal Components Using Metropolis Hasting Algorithm",
             "authors": ["Qiwen Kang", "Ruriko Yoshida"], "type": "article",
             "id": "doi:10.1007/978-3-319-96418-8_32", "relationship": "background",
             "note": "Published 2018 sampling improvement; no novelty claim for implementing Metropolis-Hastings."},
            {"title": "Tropical principal component analysis on the space of phylogenetic trees",
             "authors": ["Robert Page", "Ruriko Yoshida", "Leon Zhang"], "type": "article",
             "id": "doi:10.1093/bioinformatics/btaa564", "relationship": "background",
             "location": "Algorithms 4.2-4.4",
             "note": "Tree-perturbation proposals leave the observed-row support, so the support obstruction is not a negative result about this continuous sampler."},
            {"title": "Projected Gradient Descent Method for Tropical Principal Component Analysis over Tree Space",
             "authors": ["Ruriko Yoshida"], "type": "article",
             "id": "doi:10.3390/math13111776", "relationship": "background",
             "note": "Later optimization work checked for source fidelity and bounded novelty assessment."},
            {"title": "Tropical convexity via cellular resolutions",
             "authors": ["Florian Block", "Josephine Yu"], "type": "article",
             "id": "doi:10.1007/s10801-006-9104-9", "relationship": "background",
             "location": "Section 4",
             "note": "Tropical cyclic/moment-curve configurations are classical. Their extremality is not claimed as new."},
            {"title": "Improved complexity bounds for location problems on the real line",
             "authors": ["Refael Hassin", "Arie Tamir"], "type": "article",
             "id": "doi:10.1016/0167-6377(91)90041-M", "relationship": "background",
             "note": "Ordered location dynamic programming is classical. The contribution is the exact tropical loss reduction and its concrete certificate."},
        ],
        "related_formalizations": [],
        "status": {
            "scope": "Source-reviewed uncompiled Lean proof draft. Explicit projection, cyclic residual, exact support obstruction, finite-sample strict-topology triangle, weighted insertion identity, every path/subset correspondence, and optimality/attainment from Bellman certificates. Bellman certificate conditions match the paper literally. No Stiefel-space claim.",
            "sorry_count": 0, "sorry_in_definitions": 0,
            "axioms": ["propext", "Quot.sound", "Classical.choice"],
            "main_results": [
                {"declaration": "CertifiedSampling.curve_distance", "file": "CertifiedSampling/Curve.lean",
                 "sorry_count": 0, "comparator_config": "palomar/CertifiedSampling/comparator.json"},
                {"declaration": "CertifiedSampling.fixed_topology_triangle", "file": "CertifiedSampling/Obstruction.lean",
                 "sorry_count": 0, "comparator_config": "palomar/CertifiedSampling/comparator.json"},
                {"declaration": "CertifiedSampling.certified_row_optimum", "file": "CertifiedSampling/Dynamic.lean",
                 "sorry_count": 0, "comparator_config": "palomar/CertifiedSampling/comparator.json"},
            ],
        },
        "automation": {
            "methods": [{"method": "agent", "models": ["GPT-6 Astra Pro"], "framework": "OpenAI Codex",
                         "tool_setup": "Research agent wrote proofs, uncompiled Lean source, exact rational DP and replay checker, and paper. Coordinating agent and independent peer reviewed the mathematical core and source correspondence.",
                         "cost": {"wall_time": "not tracked", "spend_usd": "not tracked", "hardware": "shared Linux environment"},
                         "prompting_notes": "One question per PR; strengthen results, respect existing sampling literature, and deliver paper, matching uncompiled Lean draft, and Palomar package."}],
            "notes": "No human line-by-line review, Lean compilation, kernel audit, Comparator/NanoDa execution, or Palomar submission. Listed standard axioms are permitted/expected pending executable audit.",
        },
        "fidelity": {
            "divergences": "Partial result for tropical polytopes under the original observed-row restriction. Existing full-space Metropolis methods are credited and outside the negative theorem. The DP formalization verifies an explicit Bellman certificate and proves actual subset optimality, not the Python control flow or finite-min table construction. Coordinate ultrametric representatives may be negative; ordinary tree realization after a positive common translation is cited standard background. Runtime arithmetic counts and finite numerical experiments are not claimed kernel verified.",
        },
        "review": {
            "status": "agent-reviewed-uncompiled", "reviewers": ["research agent", "independent peer agent", "coordinating agent"],
            "notes": "Direct source and mathematical review; 2,261 residual checks, 2,261 insertion checks, 272 DP instances against 6,688 subsets, 4,521 strict-topology observations covered, and four corrupted certificates rejected. No Lean compilation.",
        },
        "alignment": {
            "namespace": "CertifiedSamplingChallenge",
            "statements": [{"source": label, "lean": "CertifiedSamplingChallenge."+name,
                            "module": "CertifiedSampling.Solution", "status": "draft-uncompiled"}
                           for name, label, _, _ in TARGETS],
            "excluded_background": ["graph realization of projective ultrametric coordinates",
                                    "formal refinement of Python loops to Bellman table construction",
                                    "arithmetic-operation and bit-level runtime bounds",
                                    "empirical checks and bounded literature search"],
        },
        "acknowledgements": "Lean 4, Mathlib, Python's exact Fraction arithmetic, and the authors of the cited work.",
    }
    (PAL / "formalization.yaml").write_text(
        "# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json\n"+
        yaml.safe_dump(metadata, allow_unicode=True, sort_keys=False, width=110))
    print(f"Prepared {len(TARGETS)} independent Palomar targets; no Lean compilation.")


if __name__ == "__main__":
    main()
