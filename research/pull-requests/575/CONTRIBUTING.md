# Contribution standard

[Formal Phylogenetics](https://github.com/formal-phylogenetics) welcomes named human contributors, including people using AI systems for research. A package is a **claim by its contributor(s)**, not a provisional object with a generic "draft" status. A claim can be a complete answer, a partial theorem, a literature resolution, a formal statement or an audit. Coverage, human review and machine verification are recorded independently.

This is the target standard; follow the [transition plan](MIGRATION.md) until the new paths are activated. See [credit and responsibility](CONTRIBUTORS.md) and [applicable licensing](LICENSING.md).

## 1. Select and scope

Read `questions.tsv` and the source paper, including definitions and quantifiers. Search all existing packages, open and closed PRs, issues, and primary literature for answers and equivalent formulations. In the transition, use `drafts.tsv` and the existing question-directory/PR indexes; in the new layout use `answers.tsv` and `answers/<question-id>/`. Cite precise theorem/page/DOI references; distinguish known results from new contributions. For coordination, comment on the relevant issue/PR or open an issue naming the question ID and intended scope. Coordination is not an exclusive reservation.

One PR should contribute or revise one claim for one primary question. Different contributors or materially independent answers to the same question get different claim IDs; revisions of the same claim keep its ID. Do not overwrite another person's answer. A statement-only formalization is legitimate but is not a mathematical resolution.

## 2. Canonical directory structure

```text
/
  README.md                 purpose, navigation, citation and status
  CITATION.cff              repository citation
  CONTRIBUTING.md           contribution and package contract
  CONTRIBUTORS.md           attribution and responsibility
  contributors.tsv          registered human contributors
  AGENTS.md                 agent workflow and example prompt
  LICENSE                   applicable root license
  LICENSING.md              scope, third-party and history policy
  questions.tsv             canonical question catalogue
  answers.tsv               generated claim index
  questions/
    <question-id>/
      README.md             generated question, source, status, claim links
  answers/
    <question-id>/
      <claim-id>/
        README.md            self-contained claim landing page
        claim.json           structured authorship, scope and provenance
        VERIFICATION.md      reproducible evidence and limitations
        CITATION.cff         optional claim-specific bibliographic metadata
        paper/
          paper.tex          self-contained manuscript
          references.bib     bibliographic sources
          paper.pdf          compiled paper, if build available
          figures/           optional local figures and their source
        lean/
          lean-toolchain     pinned Lean release
          lakefile.toml      OR lakefile.lean, not both
          lake-manifest.json pinned dependency revisions
          <Module>/
            Definitions.lean
            Lemmas.lean
            Main.lean        proof development (split as necessary)
          scripts/
            Audit.lean       target axiom audit
            ...              statement sync / comparison scripts
          palomar/
            <Module>/
              Challenge.lean
              Solution.lean
              comparator.json
              formalization.yaml
        checks/
          README.md          optional independent check instructions
          ...                scripts, small data and certificates
  tools/
    scripts/                 reusable indexing, validation and packaging
    templates/               blank contribution templates
    checks/                  reusable cross-package test infrastructure
  .github/
    pull_request_template.md
    workflows/               CI and project-wide validation
```

Use the exact question ID from the catalogue. Choose a stable claim slug such as `vltanh-fixing-taxon-extremum` (lowercase letters, digits, hyphens, and no path separators). Its global identifier is `<question-id>/<claim-id>`. The contributor prefix is a naming convention, not an ownership rule. Namespaces and internal proof module names should be meaningful and stable.

The README, manifest and verification record are mandatory for all new claims. Complete and partial mathematical answers should include a substantive paper and matching Lean development, with a Palomar package for formalized research results; report missing pieces explicitly instead of manufacturing placeholders. For statement-only work, include the statement and formal definitions (and a clear note explaining its source fidelity), not a fake proved Solution. Literature or audit notes may use a substantive Markdown or TeX explanation instead of a full paper if the claim does not warrant one. Optional files must not be empty promises.

## 3. README format

Use the following headings in order:

1. **Title and summary:** precise result title, claim ID, question ID, named claimant(s), authors, coverage, current review and verification summary, and one-paragraph scientific motivation.
2. **Original question:** bibliographic source with DOI/URL and exact statement/location; identify every requested component, model assumption and definition. Quote short statements appropriately; otherwise give a faithful paraphrase and link.
3. **Claim:** numbered mathematical statements with quantifiers, ranges, and conclusions; clearly identify restrictions, counterexample scope or conditional hypotheses. Do not substitute a weaker question silently.
4. **Significance and proof idea:** why it matters, what is new versus known, and how the argument or algorithm works.
5. **Paper and formalization:** link manuscript/source, map each theorem to its Lean declaration, document source equivalence and any divergences.
6. **Verification and limitations:** link VERIFICATION.md, state actual human and mechanical evidence, list all unresolved parts and assumptions. An accepted PR is not peer review.
7. **Citation and credits:** copyable claim citation, source-paper references, named human roles and explicit AI/model attribution. Link claim.json and the contributor register.

## 4. Paper format

Use `paper/paper.tex` with a standard article/amsart class, standard AMS math environments and an uncluttered scholarly style. Commit the source, references and required local inputs; render `paper.pdf` when available. Use a descriptive filename only for additional appendices, not as a replacement for the canonical entry point.

Required content for a full mathematical paper:

- Title and **human author byline**, with consent; affiliations/ORCID optional. Credit AI assistance and other contributors explicitly in acknowledgements, not as human authors.
- Abstract: original problem, exact result, scope, methods and significance; no unsupported novelty claim.
- Introduction: biological/mathematical motivation, original source and its question, relevant literature and what is new.
- Definitions and notation: phylogenetic objects, model, quantifiers, hypotheses, equivalences to the source.
- Main results: numbered theorems/lemmas, statement of the original question and precise answer. Prove each claim with a self-contained argument or properly cited established theorem. Include sharp examples, boundary cases and limitations as applicable.
- Algorithm/results section when relevant: pseudocode, inputs/outputs, correctness, time/space complexity, statistical conditions, and reproducible experiments. Finite checks do not prove an unrestricted claim without a justified reduction.
- Formal verification section: paper-to-Lean theorem table, exact toolchain, assumptions and differences, which evidence was actually checked, and Palomar information if applicable.
- Conclusion/open parts; author contributions and AI disclosure; references with DOI/arXiv/URL and stable identifiers.

The paper and Lean must assert the same mathematical claims, including scope and quantifiers. A formalized auxiliary theorem is not a proof of the original question without a justified bridge. A partial answer must state both what is proved and what remains open.

## 5. Lean and Palomar format

Keep definitions transparent, proof modules modular, dependencies pinned and checkable. Use the source statement as the target before devising the proof. The current [Palomar submission standard](https://palomar-registry.org/how-to-submit) is authoritative for external registration.

For an applicable Palomar package, place the following in the selected nested Lake project:

| File | Required content |
| --- | --- |
| Challenge.lean | Small independent, human-auditable definitions and exact target declarations, with docstrings and permitted core/allowlisted imports only. Deliberate `sorry` is allowed here to state the challenge. |
| Solution.lean | Same declaration names and types, actual proofs from the proof library; do not import/assume admitted Challenge results. |
| comparator.json | Dotted `challenge_module` and `solution_module`, exact compared `theorem_names` and `definition_names`, standard permitted axioms only. |
| formalization.yaml | Upstream v0.4 metadata: project name, description, human authors, license, responsible maintainers, classifications, bibliographic source relationships and originality, automation, status, review, statement alignment and fidelity gaps. |

Use `module` headers on every regular Lean source and split files to meet Palomar's current whole-repository limits (10,000 lines per regular Lean file; Challenge additionally at most 1,000 lines/100 KiB, preferably substantially shorter). Ensure the Challenge depends only on Palomar-allowed statement dependencies, while Solution can use pinned proof dependencies. Use exactly one Lakefile and commit the manifest. The three standard axioms are `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, `Lean.ofReduceBool`, custom axioms or unproved assumptions in purported proofs. Explicit conditional hypotheses are allowed when they are part of the stated claim.

A typical Comparator file (replace names with the actual declarations):

```json
{
  "challenge_module": "Claim.Challenge",
  "solution_module": "Claim.Solution",
  "theorem_names": ["ClaimStatement.main_result"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]
}
```

Use the [formalization.yaml standard](https://github.com/mathlib-initiative/formalization.yaml) and the [Palomar starter](https://github.com/PalomarRegistry/PalomarTemplate) for exact schema and toolchain compatibility. The project license must match the root license for the exact submitted commit. An AI system belongs in automation metadata; no invented human review, affiliation, author endorsement, submission status or costs. Use original-proof sources for genuinely original proofs and source-based relationships for known results, as required by the registry.

Record the full commit SHA and paths for any external submission:

```text
project_path: answers/<question-id>/<claim-id>/lean
comparator_config_path: answers/<question-id>/<claim-id>/lean/palomar/<Module>/comparator.json
formalization_metadata_path: answers/<question-id>/<claim-id>/lean/palomar/<Module>/formalization.yaml
```

Preparing files is not registering a result. Obtain authorization from responsible authors/maintainers before submission; a successful local Comparator run is not a Palomar registration. See the [licensing proposal](LICENSING.md) and [migration plan](MIGRATION.md) for existing immutable registrations.

## 6. Structured claim and verification records

The mandatory `claim.json` uses the following fields; see the [template](tools/templates/claim/claim.json).

| Field | Meaning |
| --- | --- |
| schema_version | Metadata contract version, initially 1 |
| question_id, claim_id, title | Stable identifiers and title |
| kind | proof, counterexample, algorithm, characterization, literature, formalization, audit, other |
| coverage | complete, partial, not-an-answer (relative to the primary question) |
| lifecycle | active, superseded, withdrawn |
| claimants, authors | Arrays of registered human contributor IDs; claimants accept responsibility, authors match the byline |
| credits | Array of contributor IDs, role strings and concrete work descriptions |
| automation | Array of tools/models, framework and actual roles; empty only when none used |
| scope, limitations | Exact claimed result, restrictions and unresolved parts |
| settles, advances | Question IDs fully answered or meaningfully advanced by this contribution; disjoint |
| review | Human review status (not-reviewed, reviewed, concerns-raised), named registered reviewers and notes |
| verification | Separate results for lean_build, axiom_audit, comparator, independent_checks, statement_fidelity; each records state and evidence |
| provenance | Original source references, related claim IDs, PR URLs/commit history and applicable license |
| palomar | Optional external records, with full immutable SHA, actual paths and entry URL/status |

Use verification states `not-run`, `passed`, `failed`, `timeout`, `not-applicable` and `unknown` for legacy evidence that cannot be recovered. A passed build is not an axiom audit, Comparator result or source-fidelity check. State whether the fidelity check was human, AI-assisted or automated and what was actually compared. Link exact evidence, commands, toolchain, dependencies and the checked revision in VERIFICATION.md; do not pretend a check was run. A check of an earlier commit must be identified as such, not silently applied to the current revision.

Typical checks, from the package root (adapt paths to the actual project):

```sh
(cd paper && latexmk -pdf paper.tex)
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# If provided:
# python3 scripts/sync_challenge_defs.py --check
# lake env lake comparator --config=palomar/Claim/comparator.json
cd ..
# Run the documented checks/ commands
```

No generic Draft/Verified label is assigned to the contribution. Its claim remains attributable even if it is uncompiled, challenged, superseded or withdrawn. A mathematical correction updates lifecycle and evidence without erasing historical credit.

## 7. Index and PR review

The primary question has one stable ID. Keep question status (Open, Partial, Claimed, Solved) separate from individual coverage and evidence. A complete unpublished answer supports Claimed; a partial result supports Partial if no stronger answer exists; Solved requires a checked published resolution. Statement-only and audit contributions do not settle the question by themselves. Do not downgrade valid earlier evidence because a new claim is narrower. For a retraction, recompute status from remaining valid evidence.

After migration, the answer index is generated from claim manifests and the contributor register. Catalogue entries and generated question pages link stable claim IDs. Run the index/validation commands in the repository and review the scoped diff; do not manually invent index or verification entries. Once the migration activates `answers/`, run:

```sh
python3 tools/scripts/index_claims.py
python3 tools/scripts/index_claims.py --check
python3 tools/checks/test_index_claims.py
```

The validator checks the manifest structure, contributor and question IDs, scope, evidence fields and generated index; it does not verify mathematical correctness, authorship consent or copyright ownership. Until the migration is activated it deliberately refuses to replace the legacy index with an empty one. See [MIGRATION.md](MIGRATION.md) for the migration sequence.

Fork if needed, branch from main and submit one focused PR using the [template](.github/pull_request_template.md). Include the exact question and claim IDs, scope, novelty, paper/Lean mapping, evidence, limitations, named authors/claimants, roles, AI disclosure and rights/consent confirmation. Use existing labels `Claimed`, `Partial`, `Literature` when appropriate; never use a complete-answer label for a mere formal statement.

Maintainers check the original statement, provenance, attribution, correctness and scope, licensing, and reproducibility. They may include a clearly scoped claim even if some verification is pending; this is not endorsement or peer review. Reviewers should preserve distinct independent claims and evidence rather than overwrite them.

See [AGENTS.md](AGENTS.md) for a copyable AI-agent workflow.
