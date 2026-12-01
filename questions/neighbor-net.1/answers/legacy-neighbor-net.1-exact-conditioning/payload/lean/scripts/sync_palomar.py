#!/usr/bin/env python3
"""Generate/check independent Palomar definitions and exact source signatures.

This is a source synchronizer, not a Lean parser, compiler, or kernel checker.
The extraction is deliberately restricted to this project's top-level
declarations. Both environments contain the same source-derived definitions
under NeighborConditioningChallenge; only Solution imports the proof library.

Run from the question directory:
  python lean/scripts/sync_palomar.py
  python lean/scripts/sync_palomar.py --check
Requires PyYAML for metadata serialization; it never invokes Lean or Lake.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

import yaml

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
DEST = LEAN / "palomar" / "NeighborConditioning"
LIBRARY = "NeighborConditioning"
CHALLENGE = "NeighborConditioningChallenge"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
SCOPES = "open scoped BigOperators Matrix.Norms.L2Operator\nopen Matrix\n"
VARIABLES = "variable {I J : Type*} [Fintype I] [Fintype J]\n"

# module, theorem, explicit application arguments, paper locator
TARGETS = [
    ("Core", "splitDistance_is_separation", "s x y", "Theorem 1: literal split entries"),
    ("Core", "B_eq_mixed_basis", "hn p q", "Theorem 1: compound/four-point bridge"),
    ("Core", "B_mul_A", "hn", "Theorem 1: left inverse"),
    ("Core", "A_mul_B", "hn", "Theorem 1: right inverse"),
    ("Core", "realB_mul_realA", "hn", "Real-matrix correspondence: left inverse"),
    ("Core", "realA_mul_realB", "hn", "Real-matrix correspondence: right inverse"),
    ("Spectral", "secondCompound_mul", "M N", "Theorem 2: compound multiplication"),
    ("Spectral", "B_diagonalization", "hn", "Theorem 2: inverse diagonalization"),
    ("Spectral", "A_diagonalization", "hn", "Theorem 2: reciprocal diagonalization"),
    ("Spectral", "complete_singular_diagonalization", "hn", "Theorem 2: complete positive Gram witness"),
    ("Spectral", "norm_A_exact", "hn", "Corollary 3: exact norm of A"),
    ("Spectral", "norm_B_exact_even", "hm", "Corollary 3: exact inverse norm, even n"),
    ("Spectral", "norm_B_exact_odd", "hm", "Corollary 3: exact inverse norm, odd n"),
    ("Spectral", "conditionNumber_even", "hm", "Corollary 3: exact condition number, even n"),
    ("Spectral", "conditionNumber_odd", "hm", "Corollary 3: exact condition number, odd n"),
    ("Certificates", "primal_dual_identity", "M d w y", "Proposition 4: exact gap identity"),
    ("Certificates", "weak_duality", "M d hw hy", "Proposition 4: weak duality"),
    ("Certificates", "kkt_optimal", "M d hw hz", "Proposition 4: sufficient KKT inequality"),
    ("Certificates", "objective_gap_bound", "M d hz hy", "Proposition 4: objective error"),
    ("Certificates", "fitted_error_certificate", "M d hw hz hy", "Proposition 4: fitted error"),
    ("Certificates", "coefficient_error_certificate", "M d hw hz hy hcurv", "Proposition 4: generic coefficient error"),
    ("Certificates", "dual_error_certificate", "M d hw hz hy", "Proposition 4: dual error"),
    ("Certificates", "safe_screen", "M d hw hz hy i hs hstrict", "Proposition 4: safe zero-coordinate screen"),
    ("Certificates", "circular_dual_feasible", "hn s hs", "Circular certificate: concrete dual constructor"),
    ("Certificates", "fitted_nonexpansive", "M d e hw hz", "Fixed-order data stability: fitted values"),
    ("Certificates", "coefficient_stability", "M d e hw hz hcurv", "Fixed-order data stability: generic curvature"),
    ("Certificates", "circular_inverse_energy", "n x", "Circular certificate: real/complex norm transfer"),
    ("Certificates", "circular_lower_energy", "hn x", "Circular certificate: concrete inverse energy bound"),
    ("Certificates", "circular_coefficient_error", "hn d hw hz hy", "Circular certificate: exact inverse-norm error bound"),
    ("Certificates", "circular_coefficient_stability", "hn d e hw hz", "Fixed-order data stability: concrete circular matrix"),
]


def without_comments(text):
    """Mask nested Lean comments, preserving strings and line positions."""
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
        raise ValueError("Unterminated comment or string in source")
    return "".join(out)


DECL = re.compile(
    r"(?m)^(?:(?:private|protected|noncomputable)\s+)?"
    r"(?:@\[[^\n]*\]\s+)?(?P<kind>abbrev|def|theorem|lemma)\s+"
    r"(?P<name>[A-Za-z0-9_]+)\b"
)


def declarations(module):
    text = without_comments((LEAN / LIBRARY / f"{module}.lean").read_text())
    starts = list(DECL.finditer(text))
    result = {}
    for number, match in enumerate(starts):
        end = starts[number+1].start() if number+1 < len(starts) else len(text)
        block = text[match.start():end]
        scope = re.search(r"(?m)^(?:namespace|end|variable|open|noncomputable section)\b", block)
        if scope:
            block = block[:scope.start()]
        block = "\n".join(line.rstrip() for line in block.strip().splitlines())
        if ":=" not in block:
            raise ValueError(f"No body delimiter in {module}.{match['name']}")
        header = block.split(":=", 1)[0].rstrip()
        result[match["name"]] = {"kind": match["kind"], "text": block, "header": header}
    return result


def qualified(module, name, namespace=CHALLENGE):
    return f"{namespace}.{'Certificates.' if module == 'Certificates' else ''}{name}"


def canonical_data():
    modules = {name: declarations(name) for name in ("Core", "Spectral", "Certificates")}
    definitions = []
    for module, declarations_ in modules.items():
        for name, decl in declarations_.items():
            if decl["kind"] in ("def", "abbrev"):
                definitions.append((module, name, decl["text"]))
    assert len(definitions) == 33, "Review a changed canonical definition inventory"
    assert len(TARGETS) == 30
    assert len({qualified(m, n) for m, n, _, _ in TARGETS}) == len(TARGETS)
    return modules, definitions


def definition_block(definitions):
    out = ["-- BEGIN CANONICAL DEFINITIONS", f"namespace {CHALLENGE}", ""]
    for module, _, text in definitions:
        if module != "Certificates":
            out.extend([text, ""])
    out.extend(["namespace Certificates", "", VARIABLES.rstrip(), ""])
    for module, _, text in definitions:
        if module == "Certificates":
            out.extend([text, ""])
    out.extend(["end Certificates", f"end {CHALLENGE}", "-- END CANONICAL DEFINITIONS", ""])
    return "\n".join(out)


def interface(modules, definitions, solution):
    dependency = f"{LIBRARY}.Main" if solution else "Mathlib"
    description = (
        "Exact independent Challenge signatures, discharged by the source-reviewed library."
        if solution else
        "Independent Palomar targets: imports Mathlib only; all definitions are explicit."
    )
    out = [f"import {dependency}\n", "/-!", description,
           "Generated by lean/scripts/sync_palomar.py. Lean compilation has not been run.",
           "Only Challenge theorem bodies contain intentional proof holes.", "-/",
           "noncomputable section", SCOPES.rstrip(), "", definition_block(definitions),
           f"namespace {CHALLENGE}", ""]
    nested = False
    for module, name, args, locator in TARGETS:
        if module == "Certificates" and not nested:
            out.extend(["namespace Certificates", "", VARIABLES.rstrip(), ""])
            nested = True
        header = modules[module][name]["header"]
        assert header.startswith(f"theorem {name} "), f"Unexpected target header {name}"
        out.extend([f"/-- {locator}. -/", header + " := by"])
        if solution:
            out.append(f"  exact {qualified(module, name, LIBRARY)} {args}")
        else:
            out.append("  sorry")
        out.append("")
    if nested:
        out.extend(["end Certificates", ""])
    out.extend([f"end {CHALLENGE}", ""])
    return "\n".join(out)


def audit_source():
    imports = "\n".join(f"import all {LIBRARY}.{name}" for name in
                        ("Core", "Spectral", "Certificates", "Main", "Solution"))
    target_names = ",\n   ".join("``" + qualified(m, n) for m, n, _, _ in TARGETS)
    return f'''module

public meta import Lean.Elab.Command
{imports}

/-! Future executable dependency audit; it has NOT been run in this session.
After building the project, run `lake env lean scripts/Audit.lean` from lean/.
All proof modules use `import all`, so their proof bodies are available.
The independent Challenge is deliberately not imported.
-/

open Lean Elab Command

namespace NeighborConditioningAudit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def solutionResults : List Name :=
  [{target_names}]

meta def isLibraryModule (m : Name) : Bool :=
  (`NeighborConditioning).isPrefixOf m && m != `NeighborConditioning.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut names : NameSet := {{}}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        names := names.insert c
  return names

elab "#audit_neighbor_conditioning" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for result in solutionResults do
    let axioms ← liftCoreM <| collectAxioms result
    logInfo m!"{{result}}: {{axioms}}"
    if axioms.any (!standardAxioms.contains ·) then
      bad := bad.push result
  for declaration in library do
    let axioms ← liftCoreM <| collectAxioms declaration
    if axioms.any (!standardAxioms.contains ·) then
      bad := bad.push declaration
  unless bad.isEmpty do
    throwError m!"Non-permitted axiom dependencies: {{bad}}"
  logInfo m!"Executed axiom audit for {{solutionResults.length}} targets and {{library.size}} library declarations."

end NeighborConditioningAudit

#audit_neighbor_conditioning
'''


def metadata():
    results = [{
        "declaration": qualified(m, n),
        "file": "lean/palomar/NeighborConditioning/Solution.lean",
        "sorry_count": 0,
        "comparator_config": "lean/palomar/NeighborConditioning/comparator.json",
        "literature_dependencies": [],
    } for m, n, _, _ in TARGETS]
    return {
        "version": "v0.4",
        "project": {
            "name": "Exact conditioning and certified split weights for NeighborNet",
            "description": (
                "An explicit compound-matrix inverse and full unitary spectral witness for the "
                "literal circular-split matrix; exact parity-dependent Euclidean condition numbers; "
                "real NNLS dual-gap, error, screening and fixed-order stability certificates. "
                "The broader neighbor-net.1 algorithmic question is Partial. The scoped mathematical "
                "results are Claimed, source-reviewed, uncompiled drafts."
            ),
            "authors": ["The-Anh Vu-Le"],
            "responsible_maintainers": ["The-Anh Vu-Le"],
            "license": "Apache-2.0",
        },
        "repository": {"role": "substantive-development"},
        "classification": {"arxiv": ["math.CO", "math.NA", "q-bio.PE"],
                           "msc2020": ["15A18", "65F35", "92D15"]},
        "sources": [
            {"title": "Exact conditioning and certified split weights for NeighborNet",
             "authors": ["The-Anh Vu-Le"], "type": "original-proof",
             "relationship": "formalizes", "location": "docs/paper.pdf",
             "note": "Accompanying AI-assisted research draft; source review is not kernel or human peer review."},
            {"title": "Neighbor-Net: An agglomerative method for the construction of phylogenetic networks",
             "authors": ["David Bryant", "Vincent Moulton"], "type": "article",
             "id": "doi:10.1093/molbev/msh018", "relationship": "background",
             "note": "Source of the broader 2004 weighting-efficiency question.",
             "author_endorsement": "not-contacted"},
            {"title": "NeighborNet: Improved algorithms and implementation",
             "authors": ["David Bryant", "Daniel H. Huson"], "type": "article",
             "id": "doi:10.3389/fbinf.2023.1178600", "relationship": "background",
             "location": "Section 4.1.3",
             "note": "Published quadratic matrix operations and NNLS improvements are credited; this draft addresses the remaining analytical condition-number question.",
             "author_endorsement": "not-contacted"},
            {"title": "A note on circular decomposable metrics",
             "authors": ["Victor Chepoi", "Bernard Fichet"], "type": "article",
             "id": "doi:10.1023/A:1004907919611", "relationship": "background",
             "note": "The local four-point inverse is classical; no novelty is claimed for that identity alone.",
             "author_endorsement": "not-contacted"},
        ],
        "related_formalizations": [],
        "automation": {
            "methods": [{"method": "agent", "models": ["GPT-6 Astra Pro"],
                         "framework": "OpenAI Codex",
                         "tool_setup": "Coordinated research, mathematical proof, source-level Lean API review, independent implementation checks and static Palomar preparation. No Lean invocation.",
                         "prompting_notes": "Audit untouched theoretical reconstruction questions, strengthen credible results, and supply a paper, matching source-reviewed Lean draft and Palomar package.",
                         "cost": {"wall_time": "not tracked", "spend_usd": "not tracked", "hardware": "shared container"}}],
            "notes": "Maintainer-directed, AI-assisted work. No cited-author endorsement or human line-by-line review is asserted."
        },
        "status": {
            "scope": (
                "Thirty independent targets cover the concrete inverse, full spectral witness, exact "
                "operator norms and condition numbers, generic certificates, and concrete circular "
                "error/stability bounds. Source scans report no admissions outside deliberate Challenge "
                "holes. Lean compilation, kernel checking, executable axiom audit, Comparator, NanoDa "
                "and external Palomar submission have not been run."
            ),
            "sorry_count": 0, "sorry_in_definitions": 0,
            "axiom_audit": "not executed; no observed dependency list is claimed",
            "permitted_axioms": AXIOMS,
            "catalogue_status": "Partial", "scoped_result_status": "Claimed",
            "main_results": results,
        },
        "fidelity": {
            "divergences": (
                "Definitions and target headers are copied canonically from the proof library into "
                "a separate Challenge namespace. The complete positive Gram diagonalization represents "
                "the singular-value multiset without imposing a separate sorted singular-value API. "
                "KKT existence/necessity, standard scalar consequences, separated-pair counting and "
                "prefix-sum runtime counting are explicit mathematical boundaries in docs/paper-lean-map.md. "
                "No faster general NNLS optimizer is claimed."
            )
        },
        "review": {
            "status": "agent-reviewed, uncompiled",
            "reviewers": ["OpenAI Codex research and independent review agents"],
            "notes": (
                "Mathematical/source review and pinned Mathlib declaration inspection are documented "
                "in docs/source-review.md. The supplied synchronizer and validator check literal "
                "definitions, headers, metadata and absence of source admissions. These checks do not "
                "establish elaboration or kernel acceptance; the executable axiom audit has not run."
            )
        },
        "alignment": {
            "namespace": CHALLENGE,
            "statements": [{"source": loc, "lean": qualified(m, n),
                            "module": "NeighborConditioning.Solution",
                            "status": "source proof, uncompiled"}
                           for m, n, _, loc in TARGETS],
        },
        "acknowledgements": "Lean 4, Mathlib, and the cited NeighborNet and circular-metric literature.",
    }


def expected():
    modules, definitions = canonical_data()
    comparator = {
        "challenge_module": "NeighborConditioning.Challenge",
        "solution_module": "NeighborConditioning.Solution",
        "theorem_names": [qualified(m, n) for m, n, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": AXIOMS,
        "enable_nanoda": True,
    }
    manifest = {
        "format_version": 1,
        "definition_namespace": CHALLENGE,
        "definition_count": len(definitions),
        "target_count": len(TARGETS),
        "definitions": [{"name": qualified(m, n), "source_module": f"{LIBRARY}.{m}",
                         "canonical_sha256": hashlib.sha256(text.encode()).hexdigest()}
                        for m, n, text in definitions],
        "targets": [{"name": qualified(m, n), "source_declaration": qualified(m, n, LIBRARY),
                     "header_sha256": hashlib.sha256(modules[m][n]["header"].encode()).hexdigest()}
                    for m, n, _, _ in TARGETS],
        "verification": "source synchronization only; no Lean compilation or kernel check",
    }
    return {
        DEST / "Challenge.lean": interface(modules, definitions, False),
        DEST / "Solution.lean": interface(modules, definitions, True),
        DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        DEST / "interface_manifest.json": json.dumps(manifest, indent=2) + "\n",
        DEST / "formalization.yaml": (
            "# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json\n"
            + yaml.safe_dump(metadata(), sort_keys=False, allow_unicode=True, width=100)
        ),
        LEAN / "scripts" / "Audit.lean": audit_source(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on any source/interface drift")
    args = parser.parse_args()
    outputs = expected()
    drift = []
    for path, content in outputs.items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                drift.append(str(path.relative_to(ROOT)))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    if drift:
        raise SystemExit("Source/interface drift: " + ", ".join(drift))
    print(json.dumps({"action": "checked" if args.check else "generated", "definitions": 33,
                      "targets": len(TARGETS), "files": len(outputs),
                      "lean_compilation": "not run", "axiom_audit": "not run"}, indent=2))


if __name__ == "__main__":
    main()
