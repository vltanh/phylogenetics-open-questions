#!/usr/bin/env python3
"""Synchronize an independent challenge with literal source declarations.

This checks source identity, not Lean elaboration. Inductive types retain their
original qualified names in the independent Challenge; Solution imports those
types from the proof library. The two modules must never be imported together.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

import yaml

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
LIBRARY = "BinaryUltrametricDeletion"
CHALLENGE = LIBRARY + "Challenge"
DEST = LEAN / "palomar" / LIBRARY
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]

# Source module, local source name, nested namespace, application arguments,
# exact mathematical locator. The ambient variables match the source scopes.
TARGETS = [
    ("Reduction", "reductionDistance_self", "", "G x", "Proposition 3.1: zero diagonal"),
    ("Reduction", "reductionDistance_symm", "", "G x y", "Proposition 3.1: symmetry"),
    ("Reduction", "reductionDistance_bounds", "", "G hxy", "Proposition 3.1: integer interval"),
    ("Reduction", "reductionDistance_pos", "", "G hxy", "Proposition 3.1: positivity"),
    ("Reduction", "reductionDistance_strict_triangle", "", "G hxy hyz hxz", "Proposition 3.1: strict triangles"),
    ("Reduction", "canonicalDistance_ultra", "", "x y z", "Proposition 3.1: canonical ultrametric"),
    ("Reduction", "canonicalDistance_no_equilateral", "", "hxy hyz hxz", "Proposition 3.1: resolved triples"),
    ("Reduction", "card_coverDeletions", "", "C", "Lemma 3.3: forward cost"),
    ("Reduction", "card_deletionCover_le", "", "K", "Lemma 3.2: reverse cost"),
    ("Reduction", "card_retained", "", "K", "Theorem 4.1: complement cardinality"),
    ("Reduction", "cover_iff_complement_independent", "", "G C", "Theorem 4.1: cover/independent-set equivalence"),
    ("Reduction", "retained_cover_size_independentComplement", "", "C", "Theorem 4.1: retained-size identity"),
    ("Reduction", "coverAtMost_iff_independentAtLeast", "", "G k", "Theorem 4.1: independent-set budget"),
    ("Reduction", "deletionCover_isVertexCover", "", "G K hK", "Lemma 3.2: obstruction and cover"),
    ("Reduction", "reductionDistance_eq_canonical_of_cover", "", "G hC hx hy", "Lemma 3.3: surviving entries"),
    ("Reduction", "ultraDeletionAtMost_iff_coverAtMost", "", "G k", "Theorem 4.1: ultrametric budget equality"),
    ("Reduction", "ultraDeletion_minimum_iff_cover_minimum", "", "G t", "Theorem 4.1: ultrametric minimum equality"),
    ("Reduction", "full_ultrametric_iff_edgeless", "", "G", "Corollary 4.2: full-matrix obstruction"),
    ("Tree", "edgeLength_pos", "HeightTree", "h", "Lemma 3.3: positive edge length"),
    ("Tree", "rootPathLength_eq", "HeightTree", "t ht hx", "Lemma 3.3: actual root-path sum"),
    ("Tree", "pairPathLength_eq", "HeightTree", "t ht hx hy", "Lemma 3.3: actual pair-path sum"),
    ("Tree", "canonical_tree_witness", "", "hn C", "Lemma 3.3: explicit binary tree"),
    ("Network", "singleton_impliesUltra", "WeightedRootedDAG", "N hd x y z", "Lemma 2.1: actual singleton-network obstruction"),
    ("Network", "distanceSet_self", "WeightedRootedDAG", "N x", "Lemma 2.1: diagonal convention"),
    ("Network", "displaysSingleton_of_offDiagonal", "WeightedRootedDAG", "N hdiag hoff", "Lemma 2.1: exact distinct-pair convention"),
    ("Main", "hasDAGRealization_isUltraOn", "", "h", "Lemma 2.1: finite realization predicate"),
    ("Main", "positiveBinaryTree_hasPositiveDAGRealization", "", "h", "Lemma 3.3: exact positive binary graph bridge"),
    ("Main", "positiveBinaryDAG_hasDAGRealization", "", "h", "Theorem 4.1: graph-class inclusion"),
    ("Main", "positiveBinaryTree_hasDAGRealization", "", "h", "Lemma 3.3: literal finite-DAG realization"),
    ("Main", "dag_deletion_gives_cover", "", "G K hK", "Lemma 3.2: actual network solution map"),
    ("Main", "coverDeletions_hasPositiveBinaryTree", "", "G hn hC", "Lemma 3.3: actual positive binary solution map"),
    ("Main", "coverDeletions_hasPositiveBinaryDAG", "", "G hn hC", "Lemma 3.3: full positive binary graph witness"),
    ("Main", "dagDeletionAtMost_iff_coverAtMost", "", "G hn k", "Theorem 4.1: literal DAG budget equivalence"),
    ("Main", "positiveBinaryDAG_budget_iff_coverAtMost", "", "G hn k", "Theorem 4.1: positive binary graph budget equivalence"),
    ("Main", "dagDeletion_minimum_iff_cover_minimum", "", "G hn t", "Theorem 4.1: literal DAG minimum equivalence"),
    ("Main", "normalize_dag_deletion", "", "G hn K hK", "Theorem 4.1: normalization without extra deletions"),
    ("Main", "realization_class_budget_iff", "", "G hn F hcontains hcontained k", "Theorem 4.1: class budget equivalence"),
    ("Main", "realization_class_minimum_iff", "", "G hn F hcontains hcontained t", "Theorem 4.1: class minimum equivalence"),
    ("Main", "realization_class_full_iff_edgeless", "", "G hn F hcontains hcontained", "Corollary 4.2: invalid-input promise"),
]


def without_comments(text):
    out = list(text)
    i, depth, string = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i+2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i:i+2] = "  "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                string = False
                i += 1
            else:
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out[i:end] = " " * (end-i)
            i = end
        elif text.startswith("/-", i):
            depth = 1
            out[i:i+2] = "  "
            i += 2
        elif text[i] == '"':
            string = True
            i += 1
        else:
            i += 1
    if depth or string:
        raise ValueError("Unterminated source comment or string")
    return "".join(out)


DECL = re.compile(
    r"(?m)^(?:@\[[^\n]*\]\s+)?(?:(?:private|protected|noncomputable)\s+)?"
    r"(?P<kind>abbrev|def|theorem|lemma|inductive|structure)\s+"
    r"(?P<name>[A-Za-z0-9_.]+)\b"
)


def declarations(module):
    text = without_comments((LEAN / LIBRARY / f"{module}.lean").read_text())
    starts = list(DECL.finditer(text))
    result = {}
    for i, match in enumerate(starts):
        end = starts[i+1].start() if i+1 < len(starts) else len(text)
        block = text[match.start():end]
        scope = re.search(r"(?m)^(?:namespace|end|variable|open|section|noncomputable section)\b", block)
        if scope:
            block = block[:scope.start()]
        block = "\n".join(line.rstrip() for line in block.strip().splitlines())
        result[match["name"]] = {
            "kind": match["kind"], "text": block,
            "header": re.sub(r"^@\[[^\n]*\]\s+", "", block.split(":=", 1)[0].rstrip()),
        }
    return result


def canonical_data():
    modules = {m: declarations(m) for m in ("Defs", "Reduction", "Network", "Tree", "Bridge", "Main")}
    # Contexts are preserved explicitly; no theorem body from the proof library
    # appears in this independently reconstructed definition environment.
    groups = [
        ("Defs", "", "", [n for n, d in modules["Defs"].items() if d["kind"] in {"def", "abbrev"}]),
        ("Network", "", "", ["DirectedPath"]),
        ("Network", "DirectedPath", "variable {V : Type*} {E F : V → V → Prop} {a b c : V}",
         ["vertices", "weight"]),
        ("Network", "", "", ["WeightedRootedDAG"]),
        ("Network", "WeightedRootedDAG", "variable {V α : Type*} [Fintype V] (N : WeightedRootedDAG V α)",
         ["UpDown", "UpDown.weight", "distanceSet", "DisplaysSingleton", "UniqueParent"]),
        ("Tree", "", "", ["HeightTree"]),
        ("Tree", "HeightTree", "variable {α : Type*} [DecidableEq α]",
         ["rootHeight", "leaves", "WellFormed", "pairDistance", "edgeLength", "rootPathLength", "pairPathLength"]),
        ("Bridge", "", "", ["IsPositiveBinaryTreeDAG"]),
        ("Main", "", "", [n for n, d in modules["Main"].items() if d["kind"] in {"def", "abbrev"}]),
    ]
    definitions = []
    for module, namespace, context, names in groups:
        for name in names:
            d = modules[module][name]
            assert d["kind"] in {"def", "abbrev", "structure", "inductive"}
            definitions.append((module, namespace, context, name, d["text"]))
    return modules, groups, definitions


def definition_block(modules, groups):
    out = ["-- BEGIN CANONICAL DEFINITIONS", f"namespace {LIBRARY}", ""]
    for module, namespace, context, names in groups:
        if namespace:
            out += [f"namespace {namespace}", context, ""]
        out += [modules[module][name]["text"] + "\n" for name in names]
        if namespace:
            out += [f"end {namespace}", ""]
    return "\n".join(out + [f"end {LIBRARY}", "-- END CANONICAL DEFINITIONS", ""])


CONTEXT = """variable {n : ℕ}
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable {V α : Type*} [Fintype V] [DecidableEq α]
variable (N : WeightedRootedDAG V α)
"""


def source_name(namespace, name):
    return ".".join(x for x in (LIBRARY, namespace, name) if x)


def interface(modules, groups, solution):
    out = [f"import {LIBRARY + '.Main' if solution else 'Mathlib'}", "",
           "/-! Independent Palomar interface. Source-reviewed, uncompiled.",
           "Generated by sync_palomar.py; import Challenge and Solution separately. -/",
           "noncomputable section", "open scoped BigOperators", ""]
    if not solution:
        out += [definition_block(modules, groups)]
    out += [f"namespace {CHALLENGE}", f"open {LIBRARY}", "open HeightTree", CONTEXT]
    for module, name, namespace, args, locator in TARGETS:
        header = modules[module][name]["header"]
        assert header.startswith("theorem " + name), f"Unexpected target {name}"
        out += [f"/-- {locator}. -/", header + " := by",
                f"  exact {source_name(namespace, name)} {args}" if solution else "  sorry", ""]
    return "\n".join(out + [f"end {CHALLENGE}", ""])


def metadata():
    targets = [{"declaration": CHALLENGE + "." + name,
                "file": f"lean/palomar/{LIBRARY}/Solution.lean", "sorry_count": 0,
                "comparator_config": f"lean/palomar/{LIBRARY}/comparator.json",
                "literature_dependencies": []} for _, name, _, _, _ in TARGETS]
    return {
        "version": "v0.4",
        "project": {
            "name": "Taxon deletion for exact ultrametric network distances is NP-hard",
            "description": "Exact Vertex Cover reduction with positive binary ultrametric tree witnesses and actual finite-DAG singleton-distance-set necessity. Input distances are integers in [4n,5n] and have strict triangle inequalities. The original 2016 taxon-subset question receives a claimed hardness answer; the general ultrametric-outlier pairing framework is explicitly credited to prior literature.",
            "authors": ["The-Anh Vu-Le"], "responsible_maintainers": ["The-Anh Vu-Le"],
            "license": "Apache-2.0"},
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["cs.DS", "math.CO", "q-bio.PE"], "msc2020": ["68Q25", "05C85", "92D15"]},
        "sources": [
            {"title": "Taxon deletion for exact ultrametric network distances is NP-hard", "authors": ["The-Anh Vu-Le"], "type": "original-proof", "relationship": "formalizes", "location": "docs/paper.pdf", "note": "Accompanying AI-assisted draft; binary-positive refinement of the explicitly credited paired-point reduction."},
            {"title": "An algorithm for reconstructing ultrametric tree-child networks from inter-taxa distances", "authors": ["Magnus Bordewich", "Nihan Tokac"], "type": "article", "id": "doi:10.1016/j.dam.2016.05.011", "relationship": "background", "location": "Section 6, p. 58", "note": "Original exact-set maximum-taxon-subset question and network model.", "author_endorsement": "not-contacted"},
            {"title": "Metric embedding with outliers", "authors": ["Anastasios Sidiropoulos", "Yusu Wang"], "type": "article", "id": "arXiv:1508.03600", "relationship": "adapts", "location": "Appendix B.2", "note": "General ultrametric-outlier hardness and the paired-point Vertex Cover framework were already answered here. The present draft replaces the common group height with strictly increasing binary coalescence heights.", "author_endorsement": "not-contacted"},
            {"title": "Metric embeddings with outliers", "authors": ["Anastasios Sidiropoulos", "Dingkang Wang", "Yusu Wang"], "type": "article", "id": "doi:10.1137/1.9781611974782.43", "relationship": "adapts", "location": "Theorem 7.2, p. 685", "note": "Final published paired-point reduction, explicitly credited rather than claimed as new.", "author_endorsement": "not-contacted"},
            {"title": "Reconstructing an ultrametric galled phylogenetic network from a distance matrix", "authors": ["Ho-Leung Chan", "Jesper Jansson", "Tak-Wah Lam", "Siu-Ming Yiu"], "type": "article", "id": "doi:10.1142/S0219720006002211", "relationship": "background", "location": "Definition on p. 809; hardness in Section 4", "note": "Already proves largest-submatrix hardness in a different existential path-matching model; it does not assert equality of full distance sets.", "author_endorsement": "not-contacted"},
            {"title": "Reducibility among combinatorial problems", "authors": ["Richard M. Karp"], "type": "article", "id": "doi:10.1007/978-1-4684-2001-2_9", "relationship": "background", "note": "Vertex Cover complexity background used only for the paper's complexity corollary; Turing-machine NP-hardness is outside the formal target language.", "author_endorsement": "not-contacted"},
            {"title": "Vertex cover might be hard to approximate to within 2-epsilon", "authors": ["Subhash Khot", "Oded Regev"], "type": "article", "id": "doi:10.1016/j.jcss.2007.06.019", "relationship": "background", "note": "The paper transfers this conditional approximation lower bound through the exact cost maps. The Unique Games Conjecture is an explicit hypothesis; the complexity theorem is cited rather than re-proved in Lean.", "author_endorsement": "not-contacted"},
            {"title": "Efficiency of Algorithms in Phylogenetics", "authors": ["Nihan Tokac"], "type": "doctoral-thesis", "id": "https://etheses.durham.ac.uk/id/eprint/11768/", "relationship": "background", "location": "Chapters 2 and 4; Question 5.2.3", "note": "Accessible primary source for the exact positive-edge network model and subset question.", "author_endorsement": "not-contacted"},
        ],
        "related_formalizations": [],
        "status": {"scope": "Claimed mathematical reduction and explicit model bridges; source-reviewed and uncompiled. The independent Challenge alone has deliberate proof holes. No Lean compilation, kernel check, executed axiom audit, Comparator, NanoDa or external submission has run.",
                   "sorry_count": 0, "sorry_in_definitions": 0, "catalogue_status": "Claimed",
                   "axiom_audit": "not executed; no observed dependency inventory is asserted",
                   "permitted_axioms": AXIOMS, "main_results": targets},
        "automation": {"methods": [{"method": "agent", "models": ["GPT-6 Astra Pro"], "framework": "OpenAI Codex", "tool_setup": "Parallel literature/repository audit, explicit reduction, independent network and tree proof work, cross-review, exact Python enumeration, source synchronization, PDF review and package preparation. No Lean invocation.", "prompting_notes": "Prioritize untouched long-standing theoretical reconstruction questions, audit prior attempts, strengthen the original result and package one question per PR.", "cost": {"wall_time": "not tracked", "spend_usd": "not tracked", "hardware": "shared container"}}], "notes": "Maintainer-directed AI-assisted work. No source-author endorsement or human peer review is claimed."},
        "fidelity": {"divergences": "The paper uses one-based graph indices; Lean uses Fin n and adds one to the maximum index. Distances are natural numbers, tree path sums rational, and general DAG lengths real. Actual paths and finite trees are explicit. Class inclusions are stated as such, not replaced by an assumption of ultrametricity. Standard Vertex Cover NP-hardness, polynomial encoding analysis and scalar interpretation of approximation factors are explicitly outside the finite theorem targets. See docs/PAPER_LEAN_MAP.md."},
        "review": {"status": "agent-reviewed, uncompiled", "reviewers": ["OpenAI Codex research and independent review agents"], "notes": "Mathematical/source review, relevant pinned Mathlib API inspection, exact finite checks and static package checks are recorded in VERIFICATION.md. Source checks cannot establish elaboration or kernel acceptance."},
        "alignment": {"namespace": CHALLENGE, "statements": [{"source": loc, "lean": CHALLENGE + "." + name, "module": LIBRARY + ".Solution", "status": "source proof, uncompiled"} for _, name, _, _, loc in TARGETS]},
        "acknowledgements": "Lean 4, Mathlib, and the explicitly credited ultrametric-outlier and phylogenetic-network literature.",
    }


def audit_source():
    modules = [p.stem for p in sorted((LEAN / LIBRARY).glob("*.lean"))] + ["Solution"]
    imports = "\n".join(f"import all {LIBRARY}.{m}" for m in modules)
    names = ",\n    ".join("``" + CHALLENGE + "." + n for _, n, _, _, _ in TARGETS)
    return f'''module
public meta import Lean.Elab.Command
{imports}

/-! Future enforcing axiom audit; not executed. Challenge is not imported. -/
open Lean Elab Command
namespace BinaryUltrametricDeletionAudit
meta def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]
meta def targets : List Name :=
  [{names}]

elab "#audit_binary_ultrametric_deletion" : command => do
  let env ← getEnv
  let mut all : NameSet := {{}}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BinaryUltrametricDeletion).isPrefixOf m && m != `BinaryUltrametricDeletion.Challenge then
      for c in d.constNames do
        all := all.insert c
  for t in targets do
    all := all.insert t
  for declaration in all do
    let axioms ← liftCoreM <| collectAxioms declaration
    if axioms.any (!permitted.contains ·) then
      throwError m!"Non-permitted dependencies for {{declaration}}: {{axioms}}"
  logInfo m!"Executed axiom audit for {{targets.length}} targets and {{all.size}} declarations."
end BinaryUltrametricDeletionAudit
#audit_binary_ultrametric_deletion
'''


def expected():
    modules, groups, defs = canonical_data()
    names = [CHALLENGE + "." + n for _, n, _, _, _ in TARGETS]
    comparator = {"challenge_module": LIBRARY + ".Challenge", "solution_module": LIBRARY + ".Solution", "theorem_names": names, "definition_names": [], "permitted_axioms": AXIOMS, "enable_nanoda": True}
    manifest = {
        "format_version": 1, "definition_namespace": LIBRARY,
        "definition_count": len(defs), "target_count": len(TARGETS),
        "definitions": [{"name": source_name(ns, n), "source_module": LIBRARY + "." + m, "canonical_sha256": hashlib.sha256(text.encode()).hexdigest()} for m, ns, _, n, text in defs],
        "targets": [{"name": CHALLENGE + "." + n, "source_declaration": source_name(ns, n), "header_sha256": hashlib.sha256(modules[m][n]["header"].encode()).hexdigest()} for m, n, ns, _, _ in TARGETS],
        "verification": "source synchronization only; no Lean compilation or kernel verification",
    }
    return {
        DEST / "Challenge.lean": interface(modules, groups, False),
        DEST / "Solution.lean": interface(modules, groups, True),
        DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        DEST / "interface_manifest.json": json.dumps(manifest, indent=2) + "\n",
        DEST / "formalization.yaml": "# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json\n" + yaml.safe_dump(metadata(), sort_keys=False, allow_unicode=True, width=100),
        LEAN / "scripts" / "Audit.lean": audit_source(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, text in expected().items():
        if args.check:
            assert path.read_text() == text, "Source/interface drift: " + str(path.relative_to(ROOT))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    _, _, defs = canonical_data()
    print(json.dumps({"action": "checked" if args.check else "generated", "definitions": len(defs), "targets": len(TARGETS), "lean_compilation": "not run"}, indent=2))


if __name__ == "__main__":
    main()
