# Claimed: three-genome signed Breakpoint Center (gramm2003-consensus.20)

**Mathematical status: Claimed.** Gramm (2003), Section 7.5, Question 3, asks for NP-hardness with three inputs in the signed, fixed-end model. We prove NP-completeness even for positive inputs, and even when the radius equals one third of the aggregate breakpoint-median lower bound. This is a full answer to the stated conjecture, not a restricted-case conjecture about the general problem. Publication priority remains provisional.

The proof starts with the *tight-bound decision problem* in Bryant (1998), Lemma 3 and Theorem 4, splits an anchor gene, and constructs three cyclically balanced copies. Exact slack forces the two bridges and forbids sign changes and unsupported adjacencies. A center exists iff a tight source median exists. In particular the reduction does not assume that an arbitrary median can be chosen as a center.

- `docs/paper.tex`: full self-contained mathematical reduction modulo the cited published source hardness theorem.
- `SOURCES.md`: question and prior-work audit.
- `checks/verify.py`: independent finite check; 221 source triples, 884 signed slack identities.
- `lean/ThreeCenter/Defs.lean`: common definitions.
- `lean/palomar/ThreeCenter/{Challenge,Solution}.lean`: matched 13 theorem declarations; Challenge holes are intentional; Solution contains no explicit sorry.
- `lean/palomar/ThreeCenter/{formalization.yaml,comparator.json}`: draft submission metadata/configuration.
- `lean/scripts/Audit.lean`: axiom-audit commands.

Run `python3 checks/verify.py` from this directory. Lean draft is source-reviewed, **not compiled**; the graph/weight correspondence and complexity-theoretic reduction are mathematical manuscript proofs, not formal computational-complexity declarations. No claim of Lean kernel verification, schema validation, Palomar acceptance, or NanoDa verification. The package follows the repository's Fischer reference layout; manuscript is LaTeX source, not a compiled PDF. 
