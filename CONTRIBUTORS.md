# Contributor credit and responsibility

Formal Phylogenetics is a community research project. Each contribution is a claim by one or more identifiable human contributors. Inclusion does not imply endorsement by every contributor or by the project, or that any human has reviewed an AI-assisted proof.

The machine-readable [contributors.tsv](contributors.tsv) is the public register of people who have contributed work or substantive review. Currently the only research claimant is [The-Anh Vu-Le](https://github.com/vltanh).

## Register a contributor

Add a row with a stable unique lowercase ID (use a GitHub handle if appropriate), the person's preferred public name, public profile URL, optional ORCID and project role. Obtain consent before naming another person; do not invent an ORCID or expose private contact details. Changing a name or profile does not change the ID or historical credit. A contribution is not contingent on disclosing an affiliation, personal email, or ORCID.

## Credit individual claims

The canonical record is each package's `claim.json`, described in [CONTRIBUTING.md](CONTRIBUTING.md). It names:

- **Claimants:** the people who take responsibility for submitting the exact scoped claim and accept its public attribution. This does not mean they personally found or checked every argument.
- **Authors:** the human authors of the accompanying research manuscript, with consent. The byline must match that manuscript and any citation metadata. A reviewer or maintainer is not automatically a coauthor.
- **Contributors and roles:** named humans credited for their actual work, including question selection, conceptualization, mathematical investigation, formalization, software, validation, writing, review, and supervision. Use explicit role strings and describe concrete contributions. A person can have multiple roles.
- **Automation:** tools/models, frameworks, roles, relevant prompting or setup, and human supervision or review, if any. AI systems are not registered as human claimants or paper authors. Do not present an AI-generated proof as human-discovered or human-checked.
- **Prior work:** original problem proposers, authors of existing theorems, external formalizations and other upstream sources are credited bibliographically and in the source bridge. They are not made project contributors without their participation.

For each new package the PR submitter confirms that the claimants agree to be named, that the roles and author list are accurate, and that they have the rights needed to distribute the contribution under its applicable license. A maintainer checks identity/consent as appropriate before inclusion. Authorship disputes and corrections are resolved by a transparent PR; preserve earlier attribution in version history. No contributor can silently remove or appropriate someone else's credit.

## Display and citation

The root register lists people once. The generated answer index lists the claimant IDs and authors for each package. A claim's README displays the names, roles, automation and citation, and its paper uses the same author list. The manifest is the source of truth for the index; avoid maintaining unrelated manually duplicated credit tables.

Cite a claim as:

> [Human author(s) or, for a statement-only note, named claimant(s)]. *[Claim title]*. Formal Phylogenetics, question [ID], claim [ID], [immutable repository URL or DOI/version if assigned].

Also cite the source paper and the umbrella [Formal Phylogenetics](https://github.com/formal-phylogenetics) project. If an independent contributor submits a different proof of the same conjecture, retain a separate claim ID and independent credit; a revision of one claim keeps its ID and updates its revision history.

Legacy work is attributed initially to the current responsible claimant, The-Anh Vu-Le, as directed by the maintainer. Recover specific human and AI roles from the existing package, manuscript and PR metadata; do not infer human proof discovery or verification from GitHub authorship alone.
