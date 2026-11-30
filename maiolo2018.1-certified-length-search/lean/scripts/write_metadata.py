#!/usr/bin/env python3
"""Write transparent v0.4 metadata from the exact Palomar target list."""
import argparse
import json
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
DEST = ROOT / "palomar/PIPLength/formalization.yaml"


def render():
    targets = json.loads((ROOT / "scripts/targets.json").read_text())
    data = {
        "version": "v0.4",
        "project": {
            "name": "Certified length search for Poisson-indel alignment",
            "description": (
                "Exact PIP-realizable alignment-length profiles refute unimodality and "
                "show unbounded first-decrease loss and failure of every fixed patience. "
                "A factorial-aware suffix bound and complete-frontier certificate give "
                "safe stopping for arbitrary nonnegative column intensities. The model "
                "realization, literal-path reduction, profile, and certificate have "
                "complete source-reviewed Lean proof drafts; no compilation was run."
            ),
            "authors": ["The-Anh Vu-Le", "OpenAI ChatGPT agents (AI development and review)"],
            "responsible_maintainers": ["The-Anh Vu-Le"],
            "license": "Apache-2.0",
        },
        "repository": {"role": "substantive-development"},
        "sources": [
            {
                "title": "Certified length search for Poisson-indel alignment",
                "authors": ["The-Anh Vu-Le"],
                "type": "original-proof",
                "id": "maiolo2018.1-certified-length-search/docs/paper.tex",
                "location": "Sections 2-5; accompanying source and rendered paper",
                "relationship": "formalizes",
                "note": (
                    "AI-authored research draft, developed under the maintainer's direction. "
                    "Theorem statements and proof arguments correspond to the Lean source. "
                    "No human line-by-line review or kernel verification has occurred."
                ),
                "author_endorsement": "other",
            },
            {
                "title": "Progressive multiple sequence alignment with indel evolution",
                "authors": ["Massimo Maiolo", "Xiaolei Zhang", "Manuel Gil", "Maria Anisimova"],
                "id": "doi:10.1186/s12859-018-2357-1",
                "type": "article",
                "location": "Equations (1)-(5), length-layer algorithm, and Discussion",
                "relationship": "background",
                "note": (
                    "Defines the optimization objective and proposes early stopping from "
                    "an empirical single-maximum pattern. The counterexample concerns "
                    "unimodality and declining-endpoint stopping; it retains a unique "
                    "global maximizer. This source's conjectural observation is not an axiom."
                ),
                "author_endorsement": "not-contacted",
            },
            {
                "title": "Evolutionary inference via the Poisson indel process",
                "authors": ["Alexandre Bouchard-Cote", "Michael I. Jordan"],
                "id": "doi:10.1073/pnas.1220450110",
                "type": "article",
                "location": "PIP construction and marginal alignment likelihood",
                "relationship": "background",
                "note": (
                    "The general Poisson thinning likelihood and continuous-time model "
                    "interpretation are cited background. The finite JC pruning sums, "
                    "two-tip intensity simplifications, and explicit positive-rate "
                    "realizations used in this package are proved in the source."
                ),
                "author_endorsement": "not-contacted",
            },
            {
                "title": "ProPIP: a tool for progressive multiple sequence alignment with Poisson Indel Process",
                "authors": ["Massimo Maiolo", "Lorenzo Gatti", "Diego Frei", "Tiziano Leidi", "Manuel Gil", "Maria Anisimova"],
                "id": "doi:10.1186/s12859-021-04442-8",
                "type": "article",
                "relationship": "background",
                "note": (
                    "Follow-up implementation literature checked for scope and prior work. "
                    "Pinned source inspection is recorded in SOURCES.md. No assertion "
                    "is made that a current executable uses the invalid declining-profile rule."
                ),
                "author_endorsement": "not-contacted",
            },
        ],
        "related_formalizations": [],
        "classification": {"arxiv": ["q-bio.PE", "cs.DS"], "msc2020": ["92D15", "68R15", "90C39"]},
        "automation": {
            "methods": [
                {
                    "method": "agent",
                    "framework": "OpenAI ChatGPT multi-agent workspace",
                    "tool_setup": (
                        "One research agent developed the family, literal-path proofs, "
                        "suffix certificate, manuscript, exact reference code, and package. "
                        "A coordinating agent independently checked the model and supplied "
                        "the parameter/pruning proof module. A separate reviewing agent "
                        "checked the source correspondence and supplied the finite frontier "
                        "aggregation proof. Python, exact rational arithmetic, pdfLaTeX, "
                        "Poppler, and pinned Mathlib source were used; Lean was not run."
                    ),
                    "prompting_notes": (
                        "Select untouched statistical-alignment questions, strengthen the "
                        "results in the original authors' direction, and prepare one question "
                        "directory with a matching paper, reviewed uncompiled Lean draft, "
                        "and Palomar package using the requested reference layout."
                    ),
                }
            ],
            "notes": (
                "The maintainer directed selection and packaging. AI agents wrote the "
                "mathematics, manuscript, code, and formalization. No person has reviewed "
                "the proofs line by line. Costs and elapsed wall time were not tracked."
            ),
        },
        "status": {
            "scope": (
                "All numbered mathematical results in Sections 2-5 have explicit target "
                "statements and complete source proof drafts. The general PIP likelihood "
                "and standard JC transition formula are background. The Python program, "
                "machine-operation counts, and memory accounting are not formally verified."
            ),
            "sorry_count": 0,
            "sorry_in_definitions": 0,
            "verification": "source-reviewed-uncompiled",
            "axiom_audit": (
                "No custom axioms occur in proof source. Runtime dependency inspection "
                "was not executed. Comparator's intended permitted-axiom policy is "
                "propext, Classical.choice, and Quot.sound; this is not an actual dependency report."
            ),
            "main_results": [
                {
                    "declaration": "PIPLength." + name,
                    "file": "PIPLength/" + module + ".lean",
                    "sorry_count": 0,
                    "comparator_config": "palomar/PIPLength/comparator.json",
                }
                for module, name, _ in targets
            ],
        },
        "fidelity": {
            "divergences": (
                "The paper and explicit source targets use the same definitions and proof "
                "arguments. A literal path-to-matching bridge prevents weakening the "
                "original alignment search to assumed abstract weights. Positive-rate "
                "realizability is explicit. The new results extend the source question to "
                "arbitrarily many observed declines and fixed insertion/deletion ratios. "
                "Uniqueness of the global optimum is not refuted."
            )
        },
        "review": {
            "status": "agent-reviewed; source-reviewed-uncompiled",
            "reviewers": ["Coordinating OpenAI ChatGPT agent", "Separate OpenAI ChatGPT review agent"],
            "notes": (
                "Reviewed matching injectivity, path factorization and attainment, "
                "profile classification, positive-rate parameter algebra, complete-frontier "
                "coverage, and paper correspondence. Pinned Mathlib APIs were inspected. "
                "Exact Python checks, metadata schema validation, signature synchronization, "
                "source admission scans, and PDF visual review were executed. No Lean "
                "compilation, kernel replay, Comparator, NanoDa, external submission, "
                "human peer review, or exhaustive novelty verification was performed. "
                "See REVIEW.md for precise counts and limitations."
            ),
        },
        "alignment": {
            "namespace": "PIPLengthChallenge",
            "statements": [
                {
                    "source": source,
                    "lean": "PIPLengthChallenge." + name.replace(".", "_"),
                    "module": "PIPLength.Solution",
                    "status": "source-reviewed-uncompiled",
                    "note": "Identical target signature; delegates to PIPLength." + name,
                }
                for module, name, source in targets
            ],
        },
        "acknowledgements": "Lean 4, Mathlib, the original PIP authors, and the repository's reference package.",
    }
    return (
        "# yaml-language-server: $schema=../../scripts/formalization.schema.json\n"
        "# Generated by lean/scripts/write_metadata.py; no kernel verification claimed.\n"
        + yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=100)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    content = render()
    if args.check:
        if not DEST.exists() or DEST.read_text() != content:
            raise SystemExit("formalization.yaml is out of sync")
    else:
        DEST.write_text(content)
    print("PASS: v0.4 metadata matches the target list and uncompiled review status")


if __name__ == "__main__":
    main()
