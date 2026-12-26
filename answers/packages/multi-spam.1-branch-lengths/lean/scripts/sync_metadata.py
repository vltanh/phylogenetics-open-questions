#!/usr/bin/env python3
"""Maintain exact source/Palomar coverage labels in the official v0.4 format."""
from pathlib import Path
import yaml
import sync_challenge

ROOT = Path(__file__).resolve().parents[1]
TITLE = "Maximal complete-fiber correction for spaced-word branch lengths"


def main():
    metadata = {
        "version": "v0.4",
        "project": {
            "name": TITLE,
            "description": "Partial answer to multi-spam.1: exact maximal rest-measurable, acceptance-preserving column reuse for a symmetric multi-anchor score gate. General finite-taxon graph necessity and actual finite iid-law retained observables are verified in Lean. Adaptive Multi-SpaM sampling is outside scope.",
            "authors": ["The-Anh Vu-Le"], "license": "Apache-2.0",
            "responsible_maintainers": ["The-Anh Vu-Le"],
        },
        "classification": {"arxiv": ["q-bio.PE", "math.ST"], "msc2020": ["92D15", "62D05", "05C69"]},
        "sources": [
            {"title": TITLE, "authors": ["The-Anh Vu-Le"], "type": "original-proof",
             "location": "docs/paper.pdf", "relationship": "other",
             "note": "AI-assisted research draft; original question Partial. Numbered mathematical statements correspond to the supplied source. The formal scope covers the finite score gate."},
            {"title": "'Multi-SpaM': a maximum-likelihood approach to phylogeny reconstruction using multiple spaced-word matches and quartet trees",
             "authors": ["Thomas Dencker", "Chris-André Leimeister", "Michael Gerth", "Christoph Bleidorn", "Sagi Snir", "Burkhard Morgenstern"],
             "id": "doi:10.1093/nargab/lqz013", "type": "article", "location": "NAR Genomics and Bioinformatics 2(1), lqz013 (2020)",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Original branch-length question. The adaptive sampling process is not identified with score-only truncation."},
            {"title": "Fast and accurate phylogeny reconstruction using filtered spaced-word matches",
             "authors": ["Chris-André Leimeister", "Salma Sohrabi-Jahromi", "Burkhard Morgenstern"],
             "id": "doi:10.1093/bioinformatics/btw776", "type": "article", "location": "Bioinformatics 33, 971–979 (2017)",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Prior filtering, mismatch-based distances and Jukes–Cantor calibration; these are not claimed as new."},
            {"title": "Read-SpaM: assembly-free and alignment-free comparison of bacterial genomes with low sequencing coverage",
             "id": "doi:10.1186/s12859-019-3205-7", "type": "article", "location": "BMC Bioinformatics (2019)",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Acknowledges regional-similarity bias and a rough fragmentation-based mitigation."},
            {"title": "App-SpaM: phylogenetic placement of short reads without sequence alignment",
             "id": "doi:10.1093/bioadv/vbab027", "type": "article", "location": "Bioinformatics Advances 1, vbab027 (2021)",
             "relationship": "background", "author_endorsement": "not-contacted",
             "note": "Acknowledges threshold-dependent bias and supplies related distance/placement methods."},
            {"title": "A likelihood approach to estimating phylogeny from discrete morphological character data",
             "authors": ["Paul O. Lewis"], "id": "doi:10.1080/106351501753462876", "type": "article",
             "location": "Systematic Biology 50, 913–925 (2001)", "relationship": "background",
             "author_endorsement": "not-contacted", "note": "General ascertainment correction is prior methodology, not claimed as new."},
        ],
        "related_formalizations": [],
        "status": {
            "scope": "General finite-graph complete-fiber characterization, actual block replacement, explicit finite iid normalization/reindexing, score-gated retained moments, sharp DNA feasibility and standard JC/quartet inverses. The iid homogeneous candidate model and sole score gate are explicit assumptions. Adaptive reference/partner competition, depletion, genomic overlap and RAxML rejection are outside scope. Python runtime, finite rational experiments and full-tree NNLS are checked implementation material, not Lean refinement. The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.",
            "sorry_count": 0, "sorry_in_definitions": 0,
            "axioms": ["propext", "Quot.sound", "Classical.choice"],
        },
        "automation": {
            "methods": [{"method": "agent", "models": ["OpenAI ChatGPT"],
                         "framework": "OpenAI ChatGPT tool-enabled research session",
                         "tool_setup": "Exact rational enumeration, comparison of definitions and theorem statements, Lake build, Lean axiom audit and local Comparator.",
                         "cost": {"wall_time": "not tracked", "spend_usd": "not tracked", "hardware": "shared execution workspace"},
                         "prompting_notes": "Characterize correction under a score gate and distinguish the adaptive sampler."}],
            "spend_usd": "not tracked", "notes": "Verification concerns the finite model and its exported targets.",
        },
        "fidelity": {
            "divergences": "All numbered mathematical statements are represented at their stated finite-model scope. Denominator nonzero and the ordinary JC pair relation remain explicit hypotheses. The numerical branch fitter, arithmetic operation count, rational sampler counterexample and current-source audit are not formally refined.",
        },
        "review": {"status": "agent-reviewed", "notes": "The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron."},
        "alignment": {
            "namespace": "MultiSpamChallenge",
            "statements": [{"source": t["paper"], "lean": "MultiSpamChallenge." + t["name"],
                            "module": "MultiSpam.Solution", "status": "lean-verified",
                            "note": "The Solution proves the independent Challenge statement."}
                           for t in sync_challenge.targets()],
        },
        "acknowledgements": "Lean 4, Mathlib, and the cited spaced-word, ascertainment and phylogenetic-distance literature.",
    }
    out = ROOT / "palomar/MultiSpam/formalization.yaml"
    out.write_text("# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json\n" +
                   yaml.safe_dump(metadata, sort_keys=False, allow_unicode=True, width=100))
    print(f"Wrote metadata for {len(sync_challenge.targets())} targets.")


if __name__ == "__main__":
    main()
