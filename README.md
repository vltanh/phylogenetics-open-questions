# Metric-space proof packages

This clean submission snapshot contains three research developments from [PR #6](https://github.com/vltanh/phylogenetics-open-questions/pull/6). Each question has a draft paper, Lean project, independent checks, and one Palomar Challenge/Solution configuration.

| Question | Package | Scope |
|---|---|---|
| huber2015-spaces.1 | [LST extrema](huber2015-spaces.1-largest-lst-neighborhoods/) | Exact maximum and equality characterization of the published neighborhood-count objective on concrete blob-tree codes; graph interpretation boundaries are explicit. |
| lin2018.1 | [Essential tropical medians](lin2018.1-essential-ultrametric-medians/) | Essential nonstar counterexamples, prescribed ultrametric medians, global objective gap, and stability. |
| nye2017.2 | [Signed star means](nye2017.2-signed-star-means/) | Complete metric-star classification and discontinuity/nonuniqueness obstructions; general BHV PCA remains open. |

The proof sources passed the repository's full Lean build, axiom audit, sandboxed Comparator, NanoDa, and independent checks at commit e1a96f7f0106f5192b19156420f4f9a7956ee6d9. Per-package VERIFICATION.md files link the evidence. The pinned reusable Palomar workflow runs a separate full mechanical preflight for this exact snapshot. This branch is a submission artifact; no Palomar intake or registration is performed by its workflow.

Use a full commit SHA and select the question's `lean/` directory as `project_path`; its `lean/palomar/<Namespace>/comparator.json` and `formalization.yaml` are the explicit repository-relative configuration and metadata paths. One configuration corresponds to one entry. See the PR for pinned submission manifests.

Apache-2.0; the root LICENSE is authoritative. The user directed the work, and OpenAI Codex agents developed and reviewed the mathematics and formalizations. No human peer review or source-author endorsement is claimed.
