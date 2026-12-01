# Pull request archive

The [pull request index](pull-requests.tsv) records the source revisions and recorded GitHub states of PRs 1–523 and 526–575. It also records the merges of consolidation [PR #524](https://github.com/vltanh/phylogenetics-open-questions/pull/524) and [PR #525](https://github.com/vltanh/phylogenetics-open-questions/pull/525). The [question map](question-paths.tsv) gives the current package path for each PR contribution. Alternative versions of a package live together under the same question.

Live GitHub labels identify [duplicate contributions](https://github.com/vltanh/phylogenetics-open-questions/pulls?q=is%3Apr+label%3ADuplicated) and [published resolutions](https://github.com/vltanh/phylogenetics-open-questions/pulls?q=is%3Apr+label%3ALiterature). A literature-backed resolution also carries `Claimed`. Distinct proofs and executable checks can share a question directory.

Each numbered snapshot contains the files added or modified between that PR's merge base and head. It preserves the original layout and file bytes, including manuscripts, proof sources and any artifacts checked into the PR. A snapshot can depend on unchanged files from its merge base. For the complete source tree, use the head revision linked by the corresponding GitHub PR.

The [draft list](../../drafts.tsv) records the current draft packages and their verification scopes. An archived PR may contain an earlier version of a package or an alternative proposal. The archive records the proposal as submitted, with its original review status.

The [Lean build inventory](lean-build-audit.tsv) records the initial and follow-up checks across 757 Lake projects through source snapshot `ca86d1bc`. A follow-up entry takes precedence over the initial result. Axiom-audit counts refer to the configured Solution targets. A successful build by itself records compilation. The separate MSC [`Boundary.lean`](../../drafts/allman2011-clades.4-branch-length-recovery/variants/allman2011-clades.4-branch-lengths/research/Boundary.lean) checkpoint compiled against its documented dependency.

The reviewed Gambette result is in its [question directory](../../drafts/gambette2017-challenge.2-saturation-counterexample/). The [NANUQ partial result](../../drafts/nanuq.2-frontier-minimality/) is in the draft collection with its Lean sources and checkers. Its [PR #480](https://github.com/vltanh/phylogenetics-open-questions/pull/480) remains open.

The administrative registry, citation and migration proposal in [PR #575](https://github.com/vltanh/phylogenetics-open-questions/pull/575) is preserved as an unchanged [proposal snapshot](575/). It remains open for review. Its proposed policy and migration files are archived alongside the research contributions.
