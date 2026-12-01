#!/usr/bin/env python3
"""Deterministic source synchronization; never compiles Lean."""
import json
from pathlib import Path
import re
import shutil
import yaml

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/StiefelRegression"
REF = ROOT.parent / "fischer2025-perfect.3-fixing-taxon-extremum/lean"

TARGETS = [
    ("alternating_switch", "Lemma 1: concrete alternating reachable-row switch", "w f g i₀ hnot"),
    ("circuit_iff_loopFree", "Proposition 2: expanded Stiefel circuits iff covering maximum assignments", "w"),
    ("shifted_weight", "Section 2: assignment weight after subtracting fitted coordinates", "A y f"),
    ("circuit_term_shift", "Equation (2): common offset for expanded maximal-minor terms", "A y f j total hs"),
    ("lossBound_iff_distance_le", "Theorem 3: exact tropical-distance epigraph", "x y t"),
    ("regression_iff_distance", "Theorem 3: total-distance sublevel equals epigraph sublevel", "(R := R) x q"),
    ("regression_iff_branch", "Theorem 3: exact finite matching-branch reduction", "(R := R) x q"),
    ("weak_duality", "Section 4, eq:weak: rectangular assignment weak duality", "w a b hd f"),
    ("dualCertificate_sound", "Theorem 4: certificate soundness, without strong-duality hypothesis", "w hc"),
    ("dualCertificate_iff", "Theorem 4: shared-price certificates, assuming Background D explicitly", "w hduality"),
    ("indicator_iff_dualCertificate", "Theorem 5: Boolean selector model iff embedding certificate", "w"),
    ("indicator_iff_circuit", "Theorem 5: indicator model iff actual expanded Stiefel circuits, under D", "w hduality"),
    ("regression_iff_indicator", "Theorem 5: exact full indicator regression formulation, under D", "(R := R) hduality x q"),
    ("indicatorRegression_sound", "Theorem 5: feasible model is a valid regression upper certificate without D", "(R := R) x q h"),
    ("distance_nonneg", "Section 4: nonnegative objective", "x y"),
    ("row_mem_stiefel", "Section 4: row containment and nonempty finite presentation", "A i₀"),
    ("regression_has_finite_bound", "Section 4: constructive nonempty finite-cost feasible set", "(R := R) x"),
    ("selector_assignment_count", "Theorem 5: exact Boolean index-set count", "m r e"),
    ("alternating_switch_supported", "Section 5: alternating switching preserves sparse support", "support w f g hf hg i₀ hnot"),
    ("sparse_circuit_iff_loopFree", "Section 5: sparse expanded circuits iff covering supported maximum assignments", "support w f₀ hf₀"),
    ("completion_supported_weight", "Theorem 6: supported assignment weights are unchanged", "support A y T f hf"),
    ("completion_new_assignment_loses", "Theorem 6: every new assignment loses strictly on the entire box", "support A y K B hK hB hA hy f₀ g hf₀ hg"),
    ("completion_maximum_iff", "Theorem 6: exact equality of maximum-assignment families on the box", "support A y K B hK hB hA hy f₀ hf₀ f"),
    ("completion_locus_iff", "Theorem 6: exact equality of sparse and completed loci on the box", "support A y K B hK hB hA hy f₀ hf₀"),
    ("finite_sample_completion", "Theorem 7: one explicit completion preserves all fitted points", "support A f₀ hf₀ y hy"),
    ("sparse_regression_iff_finite", "Theorem 7: sparse and finite loss sublevels coincide", "(R := R) x q"),
    ("sparse_regression_iff_indicator", "Theorem 7: full extended-entry problem equals indicator model under D", "(R := R) hduality x q"),
]


def main():
    source = (LEAN / "StiefelRegression/Exchange.lean").read_text() + "\n"
    source += (LEAN / "StiefelRegression/Main.lean").read_text()
    source += "\n" + (LEAN / "StiefelRegression/Sparse.lean").read_text()
    signatures = {}
    for name, _, _ in TARGETS:
        match = re.search(r"^theorem " + name + r"\b", source, re.M)
        assert match, name
        body = re.search(r":=\s*by\b", source[match.end():])
        assert body, name
        end = match.end() + body.start()
        signatures[name] = source[match.start():end].rstrip()
    definitions = (LEAN / "StiefelRegression/Defs.lean").read_text()
    challenge = definitions + "\nnamespace StiefelRegressionChallenge\nopen StiefelRegression\n"
    solution = "import StiefelRegression.Sparse\n\nnamespace StiefelRegressionChallenge\nopen StiefelRegression\n"
    context = "\nvariable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]\n\n"
    challenge += context
    solution += context
    for name, label, arguments in TARGETS:
        comment = f"/-- {label}. Kernel-checked target; background boundaries are documented in README. -/\n"
        challenge += comment + signatures[name] + " := by\n  sorry\n\n"
        solution += comment + signatures[name] + f" := by\n  exact StiefelRegression.{name} {arguments}\n\n"
    challenge += "end StiefelRegressionChallenge\n"
    solution += "end StiefelRegressionChallenge\n"
    PAL.mkdir(parents=True, exist_ok=True)
    (PAL / "Challenge.lean").write_text(challenge)
    (PAL / "Solution.lean").write_text(solution)
    names = ["StiefelRegressionChallenge." + n for n, _, _ in TARGETS]
    (PAL / "comparator.json").write_text(json.dumps({
        "challenge_module": "StiefelRegression.Challenge",
        "solution_module": "StiefelRegression.Solution",
        "theorem_names": names, "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }, indent=2) + "\n")
    (LEAN / "scripts/Audit.lean").write_text(
        "import StiefelRegression.Solution\n\n-- Target dependency report and enforced whole-library audit.\n"
        + "\n".join("#print axioms " + n for n in names) + "\n")
    with (LEAN / "scripts/Audit.lean").open("a") as stream:
        stream.write('\nopen Lean Elab Command\n\nelab "#auditStiefelRegression" : command => do\n  let env ← getEnv\n  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n  let mut count : Nat := 0\n  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do\n    if (`StiefelRegression).isPrefixOf moduleName && moduleName != `StiefelRegression.Challenge then\n      for declaration in data.constNames do\n        count := count + 1\n        let dependencies ← liftCoreM <| collectAxioms declaration\n        unless dependencies.all (allowed.contains ·) do\n          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"\n  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."\n\n#auditStiefelRegression\n')
    (LEAN / "lakefile.toml").write_text("""name = "StiefelRegression"
version = "0.1.0"
keywords = ["math"]
defaultTargets = ["StiefelRegression", "Palomar"]

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.37.0-rc1"

[[lean_lib]]
name = "StiefelRegression"
globs = ["StiefelRegression.+"]

[[lean_lib]]
name = "Palomar"
srcDir = "palomar"
roots = ["StiefelRegression.Challenge", "StiefelRegression.Solution"]
""")
    (LEAN / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
    manifest_path = LEAN / "lake-manifest.json"
    manifest = json.loads((manifest_path if manifest_path.exists() else REF / "lake-manifest.json").read_text())
    manifest["name"] = "StiefelRegression"
    (LEAN / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (LEAN / ".gitignore").write_text(".lake/\n")
    (ROOT / ".gitignore").write_text(".lake/\n__pycache__/\n*.aux\n*.log\n*.out\n*.toc\n")
    metadata = {
        "version": "v0.4",
        "project": {
            "name": "Assignment certificates for exact Stiefel tropical regression",
            "description": "Result status: Claimed. Exact arbitrary-rank Stiefel sum-distance optimization for finite data, including extended presentations. Explicit completion preserves the entire bounded-box locus, reducing the full domain to the polynomial-size assignment-indicator model and finite rational LP optimization.",
            "authors": ["The-Anh Vu-Le"], "license": "Apache-2.0",
            "responsible_maintainers": ["The-Anh Vu-Le"],
        },
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["math.CO", "math.OC", "q-bio.PE"], "msc2020": ["14T15", "90C11", "92D15"]},
        "sources": [
            {"title": "Assignment certificates for exact Stiefel tropical regression",
             "authors": ["The-Anh Vu-Le"], "type": "original-proof",
             "location": "https://github.com/vltanh/phylogenetics-open-questions/tree/main/drafts/yoshida2019.4-assignment-regression",
             "relationship": "other", "note": "Accompanying docs/paper.tex and paper.pdf. Result status: Claimed for the complete finite-data extended-presentation domain. Kernel-checked formal targets; classical LP consequences and the nested-infimum argument have explicitly separate scope."},
            {"title": "Tropical Principal Component Analysis and Its Application to Phylogenetics",
             "authors": ["Ruriko Yoshida", "Leon Zhang", "Xu Zhang"], "type": "article",
             "id": "doi:10.1007/s11538-018-0493-4",
             "location": "Section 7, p. 596; arXiv:1710.02682v2 Definition 2.5, Theorem 2.7 and Remark 4.3",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Original question and sum-distance objective; tropical matrices allow minus-infinity entries. Finite Blue Rule nearest-point attainment is background. The sparse-domain equality preserves finite fitted-point tuples exactly and needs no sparse projection assumption."},
            {"title": "Stiefel tropical linear spaces", "authors": ["Alex Fink", "Felipe Rincón"],
             "type": "article", "id": "doi:10.1016/j.jcta.2015.06.001", "location": "arXiv:1305.6329v3, Sections 3 and 5",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Loop-free initial-matroid and assignment characterization is existing theory, reproved by alternating switching; no novelty claimed for that characterization."},
            {"title": "The Hungarian method for the assignment problem", "authors": ["Harold W. Kuhn"],
             "type": "article", "id": "doi:10.1002/nav.3800020109", "relationship": "background",
             "note": "Classical assignment optimality and duality. AssignmentDuality is an explicit hypothesis of the conditional formal targets, not a new axiom declaration."},
            {"title": "Theory of Linear and Integer Programming", "authors": ["Alexander Schrijver"],
             "type": "book", "id": "ISBN:9780471982326", "location": "Chapters 7, 10, 13, and 19",
             "relationship": "background",
             "note": "Finite rational LP optimization, attainment, polynomial-size rational witnesses and integral assignment duality. Generic LP algorithms and bit complexity are not formalized."},
        ],
        "related_formalizations": [],
        "status": {
            "scope": "Result status: Claimed for exact global prescribed-rank optimization over rank-valid finite or minus-infinity-entry presentations and finite observations. Lean build, target and whole-library axiom audits, and Comparator with Lean/NanoDa kernels passed. Sparse and finite switching, expanded circuits, explicit completion preserving the entire bounded-box locus, and equality of sparse/finite fitted-point sublevels are unconditional. Indicator completeness has the identical AssignmentDuality hypothesis in paper and Lean. Literal-minor grouping, the nested-infimum comparison and finite Blue Rule are documented boundaries. Rational LP attainment, NP membership, basis-enumeration termination and bit complexity use cited standard LP facts and are not formal targets. Polynomial running time and scalability are not claimed.",
            "sorry_count": 0, "sorry_in_definitions": 0,
            "axioms": ["propext", "Quot.sound", "Classical.choice"],
            "main_results": [
                {"declaration": "StiefelRegression.regression_iff_branch", "file": "StiefelRegression/Main.lean",
                 "sorry_count": 0, "comparator_config": "palomar/StiefelRegression/comparator.json"},
                {"declaration": "StiefelRegression.completion_locus_iff", "file": "StiefelRegression/Sparse.lean",
                 "sorry_count": 0, "comparator_config": "palomar/StiefelRegression/comparator.json"},
                {"declaration": "StiefelRegression.sparse_regression_iff_finite", "file": "StiefelRegression/Sparse.lean",
                 "sorry_count": 0, "comparator_config": "palomar/StiefelRegression/comparator.json"},
                {"declaration": "StiefelRegression.sparse_regression_iff_indicator", "file": "StiefelRegression/Sparse.lean",
                 "sorry_count": 0, "comparator_config": "palomar/StiefelRegression/comparator.json",
                 "literature_dependencies": [
                     {"statement": "Finite rectangular-assignment strong duality, present as the explicit hduality hypothesis exactly as in the paper.", "source": "Kuhn; Schrijver"}]},
                {"declaration": "StiefelRegression.regression_iff_indicator", "file": "StiefelRegression/Main.lean",
                 "sorry_count": 0, "comparator_config": "palomar/StiefelRegression/comparator.json",
                 "literature_dependencies": [
                     {"statement": "For every finite rectangular weight matrix, an integral optimum has a feasible row/column dual with the same value; this is an explicit theorem hypothesis.", "source": "Kuhn; Schrijver"}]},
            ],
        },
        "automation": {
            "methods": [{"method": "agent", "models": ["GPT-6 Astra Pro"], "framework": "OpenAI Codex",
                         "tool_setup": "Parallel research agent wrote mathematical argument, Lean source draft, exact Python checker, native-indicator exporter, and paper. Coordinating agent reviewed source fidelity and core proofs. Integration review repaired proof compatibility and theorem-header extraction, retained original definitions and library statements, then ran the pinned build, whole-library axiom audit and independent two-kernel Comparator.",
                         "cost": {"wall_time": "not tracked", "spend_usd": "not tracked", "hardware": "shared Linux environment"},
                         "prompting_notes": "Prioritize unworked tropical geometry questions; one question per PR; draft paper, matching Lean source, and Palomar package."}],
            "notes": "Lean v4.37.0-rc1 build and executable target/whole-library dependency audits passed. All 27 targets passed the independent Challenge Comparator with both Lean and NanoDa kernels. No human endorsement or Palomar registry submission is claimed.",
        },
        "fidelity": {
            "divergences": "No finite-presentation restriction remains: missing entries are explicit support data and one supported row-complete matching certifies rank validity. Finite and sparse InStiefel use exact assignment expansions of maximal-minor circuits, with grouping explained in the paper. Assignment duality remains explicit in conditional targets. The original nested-infimum comparison, LP attainment, bit bounds, NP membership and executable solver correctness are identified mathematical/background consequences rather than kernel-verified claims.",
        },
        "review": {
            "status": "agent-reviewed-kernel-checked", "reviewers": ["research agent", "coordinating agent"],
            "notes": "Core proof and source conventions reviewed. Prior checks: 7,329 circuit comparisons, 300 shifted comparisons, 606 switches, 1,728 exactly replayed regression LP branches. Completion checks: 32,481 exact optimal-family comparisons, 64,962 independent sparse/finite circuit comparisons over 601 rank-valid supports. Uncapped pure-rational reference algorithm checked on rational rank-one and full-rank fixtures. All 27 independent targets pass Lean and NanoDa comparison; the whole-library dependency audit permits only propext, Classical.choice and Quot.sound. No human review or registry submission claimed.",
        },
        "alignment": {
            "namespace": "StiefelRegressionChallenge",
            "statements": [{"source": label, "lean": "StiefelRegressionChallenge." + name,
                            "module": "StiefelRegression.Solution", "status": "kernel-checked"}
                           for name, label, _ in TARGETS],
            "excluded_background": ["literal maximal-minor grouping as explained in paper Section 2",
                                    "published Blue Rule nearest-point attainment",
                                    "generic rectangular-assignment strong duality (explicit hypothesis)",
                                    "generic rational LP attainment, polynomial-size witnesses and bit complexity",
                                    "explicit epsilon comparison with the original nested infimum",
                                    "standard-form LP basis-enumeration theorem and executable refinement",
                                    "Python or external optimizer correctness"],
        },
        "acknowledgements": "Lean 4, Mathlib, SciPy, and the authors of the cited classical results.",
    }
    (PAL / "formalization.yaml").write_text(
        "# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json\n"
        + yaml.safe_dump(metadata, allow_unicode=True, sort_keys=False, width=110))
    print(f"Prepared {len(TARGETS)} independently stated Palomar targets; no Lean compilation.")


if __name__ == "__main__":
    main()
