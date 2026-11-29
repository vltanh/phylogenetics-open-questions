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
