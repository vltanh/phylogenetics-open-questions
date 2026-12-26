#!/usr/bin/env python3
"""Generate/check independent definitions, complete proof replay and exact targets.

This is a static source check, not Lean elaboration or kernel verification.
"""
from pathlib import Path
import argparse
import json
import re

LEAN = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Arithmetic", "Partition", "Minimum", "Runs", "Examples", "Witnesses"]
CORE = ["average_union_left", "lower_union_left", "strict_union_right",
        "same_or_disjoint", "strict_diamond", "exists_run", "output_atomic",
        "output_not_root", "strip_run", "strict_run_unique", "collision_counterrun",
        "audit_iff_unique", "failed_audit_witness", "emergent_distances_distinct",
        "emergent_metric_basics", "emergent_strict_triangles", "emergent_guides",
        "project_twice", "align_trace", "recover_profile", "alignment_iff_local",
        "guide_and_alignment"]
WITNESS = ["mem_paths_iff", "uniqueBest_spec", "checked_output", "all_cases_checked",
           "exact_candidate_scores", "literal_path_counts", "distinct_sequences",
           "output_difference", "checked_each", "stable_and_unstable", "same_distance_data",
           "no_distance_only_separator", "no_distance_only_stability_classifier"]
DECL = re.compile(r"^(def|abbrev|structure|inductive|theorem|lemma|private) (\w+)\b", re.M)


def remove_comments(s):
    # All current source comments are nonnested. Reject rather than guess if that changes.
    s = re.sub(r"/\-.*?\-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def contents(module):
    return (LEAN / "GuideTies" / (module + ".lean")).read_text()


def body(module, namespace):
    text = remove_comments(contents(module))
    text = text.split("namespace " + namespace, 1)[1]
    text = text.rsplit("end " + namespace, 1)[0]
    return text


def definitions(module, namespace):
    text = body(module, namespace)
    matches = list(DECL.finditer(text))
    out = [text[:matches[0].start()]]
    for i, m in enumerate(matches):
        if m.group(1) in {"def", "abbrev", "structure", "inductive"}:
            end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
            out.append(text[m.start():end].strip() + "\n")
    return "\n".join(out).strip()


def header(name, modules):
    for module in modules:
        text = remove_comments(contents(module))
        m = re.search(r"^(theorem|lemma) " + re.escape(name) + r"\b", text, re.M)
        if m:
            return text[m.start():text.index(":=", m.start())].strip()
    raise ValueError("missing target " + name)


def expected():
    coredefs = definitions("Defs", "GuideTies") + "\n\n" + definitions("Examples", "GuideTies")
    challenge = "import Mathlib\n\n/-! Independent challenge; only its target proofs are deliberate holes. -/\n\n"
    challenge += "namespace GuideTiesChallenge\n\n" + coredefs + "\n\n"
    challenge += "\n\n".join(header(n, MODULES[:-1]) + ":= by\n  sorry" for n in CORE)
    challenge += "\n\nend GuideTiesChallenge\n\nnamespace GuideTiesChallenge.Witnesses\n\n"
    challenge += definitions("Witnesses", "GuideTies.Witnesses") + "\n\n"
    challenge += "\n\n".join(header(n, ["Witnesses"]) + ":= by\n  sorry" for n in WITNESS)
    challenge += "\n\nend GuideTiesChallenge.Witnesses\n"
    solution = "import Mathlib\n\n/-! Independent proof replay. -/\n\n"
    for module in MODULES:
        text = re.sub(r"^import [^\n]+\n", "", contents(module), flags=re.M)
        solution += text.replace("GuideTies", "GuideTiesChallenge").strip() + "\n\n"
    names = ["GuideTiesChallenge." + n for n in CORE] + ["GuideTiesChallenge.Witnesses." + n for n in WITNESS]
    config = {"challenge_module": "GuideTies.Challenge", "solution_module": "GuideTies.Solution",
              "theorem_names": names, "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
    audit = "import GuideTies.Solution\n\n\n"
    audit += "\n".join("#print axioms " + n for n in names) + "\n"
    return {"palomar/GuideTies/Challenge.lean": challenge,
            "palomar/GuideTies/Solution.lean": solution.rstrip() + "\n",
            "palomar/GuideTies/comparator.json": json.dumps(config, indent=2) + "\n",
            "scripts/Audit.lean": audit}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    for path, text in expected().items():
        target = LEAN / path
        if args.write:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
        if not target.exists() or target.read_text() != text:
            raise SystemExit("source drift: " + str(target))
    for module in MODULES:
        source = remove_comments(contents(module))
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source):
            raise SystemExit("prohibited proof-source construct: " + module)
    solution = remove_comments((LEAN / "palomar/GuideTies/Solution.lean").read_text())
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", solution):
        raise SystemExit("prohibited Solution construct")
    challenge = remove_comments((LEAN / "palomar/GuideTies/Challenge.lean").read_text())
    assert len(re.findall(r"\bsorry\b", challenge)) == len(CORE) + len(WITNESS)
    print(json.dumps({"targets": len(CORE) + len(WITNESS), "independent_definition_and_proof_replay": "match",
                      "implementation_admissions_or_custom_axioms": 0}, indent=2))


if __name__ == "__main__":
    main()
