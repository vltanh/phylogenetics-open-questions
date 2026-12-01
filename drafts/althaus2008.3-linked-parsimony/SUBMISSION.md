# Current verification (2026-12-01)

Catalogue status remains **Partial**. Pinned build, all 16 original targets, enforcing whole audit (456 public/private declarations), con-ron (6,644 verified exported declarations), NanoDa and Lean passed. See [docs/AUDIT.md](docs/AUDIT.md) and `checks/integration-evidence`. The original manuscript/PDF remain unchanged.

The source-creation record below is retained as historical provenance; its uncompiled/not-run wording predates this repair. No external submission or human review is claimed.

---

# Palomar submission package

- Repository: <https://github.com/vltanh/phylogenetics-open-questions>
- Branch prepared for review: `research/network-althaus-20261129`
- Project path: `althaus2008.3-linked-parsimony/lean`
- Challenge module: `LinkedParsimony.Challenge`
- Solution module: `LinkedParsimony.Solution`
- Comparator: `palomar/LinkedParsimony/comparator.json`
- Metadata: `palomar/LinkedParsimony/formalization.yaml`
- Manuscript: `../docs/paper.pdf` and `../docs/paper.tex`
- License: repository Apache-2.0 license.

The comparator targets 16 mathematical declarations. The source audit
reproduces independent definition/statement copies and complete Solution
proofs from the proof library. The only intentional proof placeholders are
the Challenge targets. There are no new axioms in proof-bearing sources.

This is a source-reviewed, uncompiled submission draft. Lean compilation,
kernel checking, transitive axiom auditing, Comparator and NanoDa have not
been run. The package is prepared but has not been submitted externally.
Its metadata lists the mathematical scope and all paper-only graph and
implementation boundaries. An immutable commit should be selected from the
review PR at submission time.
