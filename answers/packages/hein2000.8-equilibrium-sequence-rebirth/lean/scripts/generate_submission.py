#!/usr/bin/env python3
"""Synchronize independent specifications and exact proof signatures.

This performs source comparison only. It never invokes Lean or the Comparator.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

import yaml

ROOT = Path(__file__).resolve().parents[1]
NS = "SequenceRebirth"
DEFINITION_MODULES = ["SubsequenceDefs", "BinomialDefs"]
PROOF_MODULES = ["Subsequence", "Feasibility", "Binomial", "Dynamics",
                 "Kernel", "Thinning", "Stationarity"]


def signatures(module):
    source = (ROOT / NS / (module + ".lean")).read_text()
    return re.findall(r"(?ms)^theorem ([\w']+)\b(.*? := by)", source)


def binder_names(signature):
    """Named outer binders, ending at the theorem's top-level type colon."""
    names = []
    i = 0
    pairs = {"(": ")", "{": "}", "[": "]"}
    while i < len(signature):
        char = signature[i]
        if char == ":":
            break
        if char not in pairs:
            i += 1
            continue
        begin, opening = i, char
        stack = [pairs[char]]
        i += 1
        while stack:
            if signature[i] in pairs:
                stack.append(pairs[signature[i]])
            elif signature[i] == stack[-1]:
                stack.pop()
            i += 1
        if opening != "[":
            bound = signature[begin + 1:i - 1].split(":", 1)[0]
            found = bound.split()
            if any(not re.fullmatch(r"[\w']+", name) or name == "_" for name in found):
                raise ValueError(f"Unsupported outer binder: {bound!r}")
            names.extend(found)
    return names


TARGETS = [(module, name, binder_names(tail))
           for module in PROOF_MODULES for name, tail in signatures(module)]


def canonical_definitions():
    pieces = []
    for module in DEFINITION_MODULES:
        source = (ROOT / NS / (module + ".lean")).read_text()
        pieces.append(source[source.index("namespace " + NS):].rstrip() + "\n")
    return "\n".join(pieces)


def definition_inventory(definitions):
    stack, declarations = [], []
    for line in definitions.splitlines():
        match = re.match(r"^namespace\s+(\w+)\s*$", line)
        if match:
            stack.append(match[1])
            continue
        if re.match(r"^end(?:\s+\w+)?\s*$", line):
            stack.pop()
            continue
        match = re.match(r"^(?:noncomputable\s+)?(def|structure)\s+([\w']+)", line)
        if match:
            kind, name = match.groups()
            declarations.append({"name": ".".join(stack + [name]), "kind": kind})
    assert not stack
    return {
        "purpose": "Concrete canonical definitions copied independently into Challenge; no definition holes.",
        "namespace": NS,
        "source_sha256": hashlib.sha256(definitions.encode()).hexdigest(),
        "declarations": declarations,
        "comparator_policy": "definition_names is empty: concrete model bodies remain subject to comparison.",
    }


def source_label(module, name):
    if name == "constant_clock_obstruction":
        return "Corollary 2.2"
    if name == "positive_length_flow_asymmetry":
        return "Proposition 3.2"
    if name == "newborn_cohort_survival":
        return "Corollary 5.2"
    if name in {"iid_input_subseqScore", "binomialLength_pgf"}:
        return "Theorem 5.1"
    if name in {"insertionPreimages_length", "insertionPreimages_iid_weight",
                "iidDeletionIncoming_eq", "iid_word_balance"}:
        return "Theorems 2.1 and 3.1 (word-valued balance)"
    if name in {"subselections_self", "subseqScore_full_length", "alignedEmission_identity",
                "subseqScore_identity_full"}:
        return "Theorem 4.3 (initial-time boundary)"
    return {
        "Subsequence": "Lemma 4.1 and its finite-word normalization dependencies",
        "Feasibility": "Theorem 2.1",
        "Binomial": "Theorems 3.1 and 4.3; Lemma 4.2 (explicit coefficient algebra)",
        "Dynamics": "Lemma 4.2",
        "Kernel": "Theorem 4.3",
        "Thinning": "Theorem 5.1",
        "Stationarity": "Theorem 5.1",
    }[module]


def metadata():
    return {
        "version": "v0.4",
        "project": {
            "name": "Equilibrium sequence rebirth without an immortal link",
            "description": "Sharp finite-target feasibility and an explicit ordered-word likelihood for pure deletions, substitutions, and whole-sequence equilibrium births.",
            "authors": ["The-Anh Vu-Le"], "license": "Apache-2.0",
            "responsible_maintainers": ["The-Anh Vu-Le"],
        },
        "classification": {"arxiv": ["q-bio.PE", "math.PR"],
                           "msc2020": ["92D15", "60J27", "68R15"]},
        "sources": [
            {"title": "Equilibrium sequence rebirth without an immortal link: sharp finite-support feasibility and an exact alignment likelihood",
             "authors": ["The-Anh Vu-Le"], "type": "original-proof",
             "location": "docs/paper.pdf and docs/paper.tex in hein2000.8-equilibrium-sequence-rebirth",
             "relationship": "formalizes",
             "note": "All nine numbered results have explicit target groups. Standard finite-CTMC interpretation, renewal interpretation, and operation counting remain cited background. Human peer review is pending."},
            {"title": "Statistical Alignment: Computational Properties, Homology Testing and Goodness-of-Fit",
             "authors": ["J. Hein", "C. Wiuf", "B. Knudsen", "M. B. Møller", "G. Wibling"],
             "id": "doi:10.1006/jmbi.2000.4061", "type": "article",
             "location": "Discussion p. 276; https://www.stats.ox.ac.uk/~hein/articles/Hein.jmb.00.pdf",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Source of question hein2000.8: birth from equilibrium, whole-sequence killing, no immortal link, tractability and improved length shape."},
            {"title": "Regeneration-enriched Markov processes with application to Monte Carlo",
             "authors": ["Andi Q. Wang", "Murray Pollock", "Gareth O. Roberts", "David Steinsaltz"],
             "id": "doi:10.1214/20-AAP1602", "type": "article",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Generic regeneration hazard construction is credited prior work; no novelty is claimed for the general Restore mechanism."},
            {"title": "Markov Chains", "authors": ["J. R. Norris"],
             "id": "doi:10.1017/CBO9780511810633", "type": "book",
             "location": "Chapter 2, finite Q-matrices, matrix exponentials and backward equations",
             "relationship": "background",
             "note": "Finite CTMC existence and uniqueness identify the explicitly proved killed-death coefficients with the process. This standard bridge is not re-formalized."},
        ],
        "status": {
            "scope": f"Kernel-checked Lean development with {len(TARGETS)} targets. Concrete survivor selections, finite word masses, sharp support/rate feasibility, coefficient derivatives, normalization, binomial thinning, actual ancestral-word eigenlaw and completed-kernel stationarity. Finite-CTMC interpretation and the common-ancestor two-tip likelihood remain outside the formalization.",
            "sorry_count": 0, "sorry_in_definitions": 0,
        },
        "automation": {
            "methods": [{"method": "agent", "framework": "OpenAI Codex",
                         "tool_setup": "Parallel mathematical/source review, pinned Mathlib API inspection, independent exact finite enumeration and full-word generator checks. Pinned Lean build, target axiom audit and local Lean-kernel Comparator replay.",
                         "cost": {"wall_time": "not tracked", "spend_usd": "not tracked", "hardware": "shared Linux workspace"},
                         "prompting_notes": "Choose untouched theoretical indel questions, obtain complete results, and prepare one question per directory with matching Lean development and Palomar package."}],
            "notes": "User-directed research draft. Agents wrote the manuscript, source and checks; external submission and author endorsement are not asserted.",
        },
        "fidelity": {
            "divergences": "The original existential request is realized by a finite-capacity sequence process with substitutions, single deletions and whole-sequence births from its exact stationary distribution. There is no local insertion. The sharp feasibility/rate theorem settles all finite target length laws in this model. The binomial subfamily has a closed oriented single-lineage kernel. Concrete list experiments and all model-specific algebra/normalization/eigenlaw statements are formal targets; standard finite-CTMC uniqueness, substitution-process interpretation, renewal interpretation and operation counting are explicit background. Numerical code is not extracted or certified for rounding. Nonreversibility is proved, so a single-lineage kernel is not identified with an unrooted two-tip likelihood. The two-tip extension is recorded only as unformalized future work in RESEARCH.md."
        },
        "review": {
            "status": "agent-reviewed",
            "reviewers": ["OpenAI Codex research agent", "OpenAI Codex coordinating agent", "Independent OpenAI Codex source-review agent"],
            "notes": "Mathematical and source/API review completed. The pinned Lean build, 99-target axiom audit and local Lean-kernel Comparator replay passed. NanoDa replay is pending.",
        },
        "alignment": {"namespace": NS + "Challenge", "statements": [
            {"source": source_label(module, name), "lean": NS + "Challenge." + name,
             "module": NS + ".Solution", "status": "kernel-checked",
             "note": "Matching independent statement and checked library proof via " + NS + "." + name}
            for module, name, args in TARGETS]},
        "acknowledgements": "Lean 4, Mathlib, the original problem authors, and prior regeneration theory.",
    }


def outputs():
    definitions = canonical_definitions()
    header = "\nnoncomputable section\nopen scoped BigOperators Classical\n\n"
    challenge = "import Mathlib\n" + header
    challenge += "/- Independent specification: no proof-library imports. -/\n\n"
    challenge += "-- BEGIN SHARED DEFINITIONS\n" + definitions + "-- END SHARED DEFINITIONS\n\n"
    tail = "namespace SequenceRebirthChallenge\n\nopen SequenceRebirth\n\nvariable {α β : Type*}\n\n"
    challenge += tail
    solution = "import SequenceRebirth.Main\n" + header + tail
    audit = "import SequenceRebirth.Main\n\n/- Axiom inventory for the library target statements. -/\n"
    for module, name, args in TARGETS:
        signature = dict(signatures(module))[name]
        full = "theorem " + name + signature
        challenge += full + "\n  sorry\n\n"
        apply_args = " ".join(f"({arg} := {arg})" for arg in args)
        solution += full + f"\n  exact SequenceRebirth.{name} {apply_args}\n\n"
        audit += "#print axioms SequenceRebirth." + name + "\n"
    challenge += "end SequenceRebirthChallenge\n"
    solution += "end SequenceRebirthChallenge\n"
    config = {"challenge_module": NS + ".Challenge", "solution_module": NS + ".Solution",
              "theorem_names": [NS + "Challenge." + t[1] for t in TARGETS],
              "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    directory = ROOT / "palomar" / NS
    return {
        directory / "Challenge.lean": challenge,
        directory / "Solution.lean": solution,
        directory / "comparator.json": json.dumps(config, indent=2) + "\n",
        directory / "definitions.json": json.dumps(definition_inventory(definitions), indent=2) + "\n",
        directory / "formalization.yaml": yaml.safe_dump(metadata(), allow_unicode=True, sort_keys=False, width=100),
        ROOT / "Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            if not path.is_file() or path.read_text() != content:
                raise SystemExit(f"Out of sync: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} {len(TARGETS)} independent target signatures and canonical definitions.")


if __name__ == "__main__":
    main()
