#!/usr/bin/env python3
"""Synchronize the independent Palomar statements and pinned project layout."""
import json
import re
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
REF = ROOT.parent / "fischer2025-perfect.3-fixing-taxon-extremum" / "lean"
PAL = LEAN / "palomar" / "SimultaneousFactors"

TARGETS = [
    ("Algebra", "split_identity", "x A B hA hB hAB", "Lemma 1", "general"),
    ("Algebra", "balance_gain", "x A B", "Lemma 1", "general"),
    ("Algebra", "refinement_score", "x t h", "Theorem 2", "general"),
    ("Algebra", "refinement_scatter_score", "x t h", "Theorem 2", "general"),
    ("Algebra", "order_independent", "x t u ht hu hU hP", "Theorem 2", "general"),
    ("Algebra", "star_scatter_identity", "x U R hR", "Theorem 3", "general"),
    ("Graph", "graph_gap", "G R hR", "Theorem 4", "graph"),
    ("Graph", "graph_threshold_iff", "G R hR", "Theorem 4", "graph"),
    ("Graph", "clique_reduction", "G r hr", "Theorem 4", "graph"),
    ("Counts", "paired_counts_exact", "x hx i j", "Theorem 5", "general"),
    ("Counts", "paired_balance_zero_mean", "x A B hA hB j", "Theorem 5", "general"),
    ("Counts", "paired_regression_gain", "x A B hA hB", "Theorem 5", "general"),
    ("Counts", "paired_star_gain", "x U R hR", "Theorem 5", "general"),
    ("Counts", "row_normalization", "X s hX hs U R hR", "Theorem 5", "general"),
    ("Counts", "positive_count_clique_reduction", "G r hr", "Theorem 5", "graph"),
    ("Counts", "count_table_size", "(ι := ι)", "Theorem 5", "graph"),
    ("RankOne", "consecutive_window_optimal", "x hx n r hr hrn", "Theorem 6", "scalar"),
    ("RankOne", "rank_one_star", "x a b U R hR", "Theorem 6", "scalar"),
    ("RankOne", "rank_one_window_optimal", "x hx a b n r hr hrn", "Theorem 6", "scalar"),
    ("RankOne", "strict_greedy_counterexample", "", "Theorem 7", "scalar"),
]


def statement(module, name):
    text = (LEAN / "SimultaneousFactors" / (module + ".lean")).read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text, re.M)
    if not match:
        raise ValueError(name)
    return match.group(0)[:-len(" := by")]


def wrappers(solution):
    out = ["namespace SimultaneousFactorsChallenge\n\nopen SimultaneousFactors\n"]
    for module, name, args, paper, kind in TARGETS:
        out.append("\nsection\n")
        if kind == "general":
            out.append("variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]\n")
        elif kind == "graph":
            out.append("variable {ι : Type*} [Fintype ι] [DecidableEq ι]\n")
            out.append("variable (G : SimpleGraph ι) [DecidableRel G.Adj]\n")
        out.append(f"\n/-- {paper}; source-reviewed, uncompiled draft. -/\n")
        out.append(statement(module, name))
        if solution:
            application = f"SimultaneousFactors.{name}" + (" " + args if args else "")
            out.append(f" := by\n  exact {application}\n")
        else:
            out.append(" := by\n  sorry\n")
        out.append("\nend\n")
    out.append("\nend SimultaneousFactorsChallenge\n")
    return "".join(out)


def main():
    defs = (LEAN / "SimultaneousFactors" / "Defs.lean").read_text()
    shared = defs.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
    (PAL / "Challenge.lean").write_text(
        "import Mathlib\n\n-- Independent definitions: this file imports no proof module.\n"
        "-- BEGIN SHARED DEFINITIONS\n" + shared + "-- END SHARED DEFINITIONS\n\n" + wrappers(False))
    (PAL / "Solution.lean").write_text(
        "import SimultaneousFactors.Main\n\nnoncomputable section\nopen scoped BigOperators\n\n" + wrappers(True))
    names = ["SimultaneousFactorsChallenge." + t[1] for t in TARGETS]
    config = {"challenge_module": "SimultaneousFactors.Challenge",
              "solution_module": "SimultaneousFactors.Solution", "theorem_names": names,
              "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    (PAL / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
    (ROOT / "checks" / "targets.json").write_text(json.dumps(TARGETS, indent=2) + "\n")
    (LEAN / "lean-toolchain").write_text((REF / "lean-toolchain").read_text())
    (LEAN / "lakefile.toml").write_text((REF / "lakefile.toml").read_text().replace("FixingExtremum", "SimultaneousFactors"))
    manifest = json.loads((REF / "lake-manifest.json").read_text())
    manifest["name"] = "SimultaneousFactors"
    (LEAN / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")

    audit = (REF / "scripts" / "Audit.lean").read_text().replace("FixingExtremum", "SimultaneousFactors")
    imports = "\n".join("import SimultaneousFactors." + s for s in
                        ["Defs", "Algebra", "Graph", "Counts", "RankOne", "Main", "Solution"])
    audit = re.sub(r"(?:^import all .*\n)+", imports + "\n", audit, flags=re.M)
    audit = re.sub(r"^module\n\n", "", audit, count=1)
    audit = audit.replace("public meta import ", "import ").replace("\nmeta def ", "\ndef ")
    audit = re.sub(r"(?ms)^-- One .*?(?=^import SimultaneousFactors)",
                   "-- Import each library module and the Solution for the dependency audit.\n", audit)
    audit = re.sub(r"(?s)The library's modules.*?(?=-/)",
                   "Each library module and the Solution uses a plain import, which exposes its proofs\n"
                   "under the project's Lean layout. The traversal precomputes the library's constants.\n",
                   audit)
    paper = "[" + ",\n   ".join(f'(\"{t[3]}\", ``SimultaneousFactors.{t[1]})' for t in TARGETS) + "]"
    audit = re.sub(r"(meta def paperResults : List \(String × Name\) :=\n)\s*\[[\s\S]*?\]\n", r"\1  " + paper + "\n", audit, count=1)
    solution = "[" + ",\n   ".join("``" + n for n in names) + "]"
    audit = re.sub(r"(meta def solutionResults : List Name :=\n)\s*\[[\s\S]*?\]\n", r"\1  " + solution + "\n", audit, count=1)
    (LEAN / "scripts" / "Audit.lean").write_text(audit)

    meta = {
      "version": "v0.4",
      "project": {"name": "Simultaneous phylofactorization: an exact variance reduction and a hardness boundary",
        "description": "For a fixed least-squares metadata design, total phylofactor gain is a final-bin objective. On stars this is minimum-variance subset selection. An explicit graph-to-positive-count construction proves a CLIQUE threshold equivalence; affine-line fitted effects admit an exact consecutive-window optimizer. Source-reviewed uncompiled Lean draft; no kernel or Comparator validation is claimed.",
        "authors": ["The-Anh Vu-Le"], "license": "Apache-2.0", "responsible_maintainers": ["The-Anh Vu-Le"]},
      "classification": {"arxiv": ["q-bio.PE", "cs.DS"], "msc2020": ["92D15", "68Q25", "62H30"]},
      "sources": [
        {"title": "Simultaneous phylofactorization: an exact variance reduction and a hardness boundary",
         "authors": ["The-Anh Vu-Le"], "type": "original-proof", "relationship": "other",
         "location": "docs/paper.pdf", "note": "Accompanying manuscript; every numbered mathematical result has a draft Lean proof. Source reviewed, not compiled."},
        {"title": "Phylogenetic factorization of compositional data yields lineage-level associations in microbiome datasets",
         "authors": ["Alex D. Washburne", "et al."], "type": "article", "relationship": "background",
         "id": "doi:10.7717/peerj.2969", "location": "PeerJ 5:e2969 (2017)", "author_endorsement": "not-contacted",
         "note": "Future work, page 19, asks for simultaneous selection. This package addresses the least-squares objective with fixed design."},
        {"title": "Near-Optimal Resilient Aggregation Rules for Distributed Learning Using 1-Center and 1-Mean Clustering with Outliers",
         "authors": ["Yuhao Yi", "et al."], "type": "article", "relationship": "background",
         "id": "arxiv:2312.12835", "location": "AAAI (2024)", "author_endorsement": "not-contacted",
         "note": "One-mean-with-outliers hardness is prior work, not a novelty claim of this draft."},
        {"title": "Convex Relaxations for Permutation Problems", "authors": ["F. Fogel", "R. Jenatton", "F. Bach", "A. d'Aspremont"],
         "type": "article", "relationship": "background", "id": "doi:10.1137/130947362",
         "location": "SIAM J. Matrix Anal. Appl. 36 (2015), 1465-1488", "author_endorsement": "not-contacted",
         "note": "Lemma 2.8 is prior work on consecutive scalar minimum-variance subsets."},
        {"title": "Reducibility among combinatorial problems", "authors": ["Richard M. Karp"],
         "type": "article", "relationship": "background", "id": "doi:10.1007/978-1-4684-2001-2_9",
         "location": "Complexity of Computer Computations (1972), 85-103", "author_endorsement": "not-contacted",
         "note": "External CLIQUE NP-completeness supplies the complexity consequence. Lean formalizes the finite reduction, not Turing-machine encodings."}],
      "related_formalizations": [],
      "status": {"scope": "All seven numbered mathematical results: actual finite bin histories, potential/scatter identities, explicit graph features and positive counts, RSS bridge, exact clique thresholds, affine-line window optima and strict greedy failure. Source-reviewed and uncompiled; complexity-class membership and encoding-size analysis are external prose.",
        "sorry_count": 0, "sorry_in_definitions": 0, "axioms": ["propext", "Classical.choice", "Quot.sound"]},
      "automation": {"methods": [{"method": "agent", "models": ["GPT-6 Astra Pro"],
         "framework": "ChatGPT multi-agent session", "tool_setup": "One agent researched and wrote the package; the coordinating agent and another research agent independently reviewed the mathematical statements, source fidelity and paper-proof alignment. Exact rational checks and static package checks were run. No Lean compilation.",
         "cost": {"wall_time": "not tracked", "spend_usd": "not tracked", "hardware": "shared CPU workspace"},
         "prompting_notes": "Choose previously unworked metagenomics questions, prioritize useful algorithms or hardness, and prepare one question directory with paper, Lean draft and Palomar package."}],
         "notes": "The user directed question selection and packaging. AI systems authored the proof, code and draft. No independent human review or machine verification is claimed."},
      "fidelity": {"divergences": "The formal objects are fitted log-abundance vectors; the paired-count special case includes an explicit RSS-optimal intercept and saturated-fit bridge. A bin-refinement history is not a binary phylogeny. The sorted finite scalar list is encoded by a globally monotone sequence extended constantly after its last element. Generic clustering results are explicitly credited. Complexity classes and runtime models are not formalized."},
      "review": {"status": "agent-reviewed, source only; uncompiled", "reviewers": ["GPT-6 Astra Pro coordinating agent", "GPT-6 Astra Pro independent research agent"],
        "notes": "Mathematics, model assumptions, exact reduction, ties, proof-statement fidelity and classical prior results reviewed. 7,848 exact rational finite checks passed. Elaboration, kernel checking, enforcing axiom audit and Comparator are pending."},
      "alignment": {"namespace": "SimultaneousFactorsChallenge", "statements": [
         {"source": t[3], "lean": "SimultaneousFactorsChallenge." + t[1], "module": "SimultaneousFactors.Solution",
          "status": "proof draft; source-reviewed, uncompiled"} for t in TARGETS]},
      "acknowledgements": "Lean 4 and Mathlib. Classical variance and clustering results are credited in the manuscript."}
    header = "# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json\n"
    (PAL / "formalization.yaml").write_text(header + yaml.safe_dump(meta, sort_keys=False, allow_unicode=True))
    print(f"Generated {len(TARGETS)} independent targets, metadata, audit and dependency pins.")


if __name__ == "__main__":
    main()
