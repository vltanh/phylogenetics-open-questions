# AI-agent instructions: Formal Phylogenetics

These instructions apply to AI-assisted research contributions throughout this repository. Read [CONTRIBUTING.md](CONTRIBUTING.md) for the full policy and [README.md](README.md) for the catalogue conventions.

## Research workflow

1. **Select and scope.** Read `questions.tsv`; select a question or honor the requested ID. Read its source paper and exact statement, including all quantifiers, parameter ranges, models and requested deliverables. Prefer long-standing, tractable problems with broad theoretical or practical impact when the user leaves the choice open. Do not replace the original question with an easier variant without explicitly marking the restriction.
2. **Check existing work.** Search `drafts.tsv`, `questions/directories.tsv`, `research/pull-requests/question-paths.tsv`, existing packages, open/closed PRs and issues. Search the literature for equivalent statements and known results; record the exact references and what is already proved. If a published answer exists, report it and credit its authors rather than invent novelty.
3. **Formalize the question first.** Write the mathematical statement and faithful Lean definitions and theorem target (a standalone Challenge where appropriate). Record how the formal statement corresponds to the source. Do not add simplifying assumptions, replace the conclusion with a weaker one, or encode the conclusion in a hypothesis. If fidelity requires a theorem bridging the abstraction and the source, prove or explicitly flag that bridge.
4. **Seek an answer.** Try a proof, counterexample, characterization, algorithm or reduction as appropriate. Prioritize a full general result over a fixed-size experiment. For algorithms, state correctness, complexity and applicable data/model assumptions. Use computation to explore or independently check results, and prove any reduction needed to make finite checks sufficient for an infinite claim. If stuck, preserve real partial progress and clearly list missing steps; do not fill gaps with plausible prose.
5. **Write and align.** Use the existing draft home or the reference layout at [drafts/fischer2025-perfect.3-fixing-taxon-extremum/](drafts/fischer2025-perfect.3-fixing-taxon-extremum/). Write a self-contained manuscript and Lean proof for the same statements; document the theorem-to-declaration map, prior work, novelty, scope and reproduction. For a statement-only contribution, do not attempt to disguise placeholders as an answer.
6. **Verify honestly.** Pin dependencies; run the build, target axiom audit, statement synchronization, Comparator (for Palomar packages), and independent checks when available. A Solution may not import or otherwise assume an admitted Challenge theorem. Inspect proof dependencies for placeholders or new axioms. Record actual outcomes and limits. If tools or resources are missing, state which checks were not run, provide commands and mark the draft uncompiled as appropriate. Do not assert verification, human review, benchmark results or novelty without evidence.
7. **Package and index.** Prepare applicable manuscript, Lean, checks, audit and Palomar files. Update only the relevant catalogue/draft entries and regenerate question directories when needed. Use Settles only for a complete claimed answer; use Advances for a real partial result. Do not change the original question status for a statement-only contribution. Distinguish the catalogue's Claimed/Partial/Solved status from draft review and actual build/axiom/Comparator evidence.
8. **Submit and report.** Use one topic branch and PR per primary question, reusing existing packages. Follow the [PR checklist](.github/pull_request_template.md). Request existing labels when relevant. Describe the result, why it matters, what was checked, what is new, what remains open and the roles of AI tools and human contributors. Use only authorized repository actions; never merge your own PR, fabricate a check, or submit externally without authorization. If GitHub access is unavailable, return a patch or proposed files and the exact intended PR summary instead of claiming a push.

## Output requirements

For each question report:

- Exact ID and source statement; related drafts, PRs and literature.
- Contribution type and proposed question status; theorem/counterexample/algorithm or the statement-only scope.
- Mathematical and Lean statement correspondence, with explicit unresolved assumptions or proof gaps.
- Paths of changed files, commands actually run and results; separate manuscript, Lean and computational evidence.
- Novelty assessment, remaining work, human/AI attribution, and the PR link (if actually created).

## Copyable example prompt

Replace the question ID (or keep the selection instruction) before giving this prompt to a coding/research agent with repository access. It is intentionally suitable for both new questions and extensions.

```text
Work in https://github.com/vltanh/phylogenetics-open-questions.

Read README.md, CONTRIBUTING.md and AGENTS.md first.

Choose one theoretical question from questions.tsv that is still Open
or Partial and appears within reach, or use this ID: <question-id>.
Prioritize a complete answer with broad impact, especially a practical
algorithm, a hardness result, or a useful characterization.

Before doing research, inspect the source paper, drafts.tsv, the question
directory index, the PR-to-question map, and open AND closed PRs. Search
the literature thoroughly for existing answers, equivalent formulations
and partial results. Credit any known result and distinguish it from new work.

First formalize the exact conjecture/question in Lean 4 with Mathlib.
Preserve the original quantifiers, assumptions and conclusion. Explain
any equivalence or abstraction used. A formalized statement alone is a
valid contribution, but not a solution.

Then try to prove or disprove the question, or derive the requested
algorithm with a correctness and complexity guarantee. Seek the broadest
valid result. If the original question cannot be settled, document a
rigorous partial result and list exactly what remains open. Do not invent
a proof, theorem, citation, verification or novelty claim.

Use drafts/fischer2025-perfect.3-fixing-taxon-extremum as the reference
layout. Reuse the existing question's draft home if present. Supply a
self-contained draft paper, matching Lean statements/proofs, reproducible
checks where useful, and a paper-to-Lean theorem map. For a complete
formalization, prepare a Palomar Challenge, separate Solution, Comparator
config and metadata; do not submit to an external registry.

Run available Lean builds, axiom audits, Comparator and other checks.
Record exact commands and outcomes. If compilation is unavailable,
mark the proof Draft (uncompiled) or Source-reviewed (uncompiled) only
as justified; never claim it is mechanically verified. No admitted
theorem or new unproved axiom may masquerade as a proved result.

Use the repository's question status convention: Claimed for a proposed
complete answer, Partial for a restricted answer, Solved only for an
answer established by verified published literature. Leave the question
status unchanged for statement-only work. Update scoped catalogue/draft
entries and regenerate question directories when appropriate.

Open one focused PR targeting main for the primary question, using the
PR template and applicable labels. Do not merge it yourself. Credit
original papers, existing contributors, AI tools and actual human review.
If unable to open the PR, provide the patch and proposed PR text.
End with the PR URL (if created), exact result, verification status,
novelty and remaining gaps.
```

