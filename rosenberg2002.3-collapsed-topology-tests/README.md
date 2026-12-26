# Collapsed coalescent topology tests and a likelihood obstruction

**Question `rosenberg2002.3` (2002). Overall status: Partial. Scoped finite results: Claimed.**

With fixed sampling `(A,B,C)=(2,1,1)`, retain the species pair in the chronologically first interspecific coalescence at each independent locus. For finite positive coalescent lengths, `sign(pAB−pAC)` identifies all three species-tree topologies.

Nevertheless, if the duplicated species A is the outgroup and `6 < W=6y+xy² < 7`, its law is a boundary law of both wrong sister-topology models. In an explicit open empirical region, every nonzero count imbalance lets a wrong topology attain the saturated likelihood, with a strictly higher likelihood than the supremum of the whole true-topology model. Standard iid arguments imply wrong-topology selection probability tends to one.

The [draft paper](docs/paper.pdf) proves the finite likelihood certificate, a finite-sample impossibility theorem for uniformly valid topology tests, conditional likelihood factorization, and deterministic guarantees for a consistent threshold estimator. General arbitrary sample allocations and direct calibration of the full profile-LR statistic remain open here.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: six-page paper with complete mathematical proofs and an explicit formalization map.
- `lean/CollapsedTopology/`: complete, source-reviewed **uncompiled** proof drafts. No admitted solution proofs or custom axioms.
- `lean/palomar/CollapsedTopology/`: independent definitions-only challenge, solved wrapper, comparator configuration, target hashes, and schema-valid metadata.
- `checks/infer.py`: exact conditional p-values, topology confidence set, threshold estimator, and exact finite likelihood-failure certificate.
- `checks/oracle.py` and `checks/verify.py`: independent labelled-lineage CTMC and exact test-size/region checks.
- `submission.zip`: deterministic standalone preparation package; `MANIFEST.sha256` and archive SHA256 record its contents.

## Run

```bash
python checks/infer.py 132 128 100
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

The exact example has true outgroup law `(13/36,13/36,5/18)` at `(x,y)=(320/361,19/20)`. Counts `(132,128,100)` make a wrong sister topology fit exactly. The threshold rule selects BC; the uniformly valid 95% confidence set retains all three topologies, as the testing obstruction predicts.

## Prior work and scope

The coalescent model comes from Rosenberg (2002). The four-copy forward law and known-topology cubic inverse are reproduced with credit from [PR305](https://github.com/vltanh/phylogenetics-open-questions/pull/305), question `rosenberg2002.2`; this separate question concerns topology testing and selection. Generic binomial tests, likelihood inequalities, concentration, and boundary-continuity principles are established tools, not novelty claims. See [RESEARCH.md](RESEARCH.md).

Lean targets cover every numbered finite assertion, including the literal finite product-experiment testing obstruction. The iid probability-limit consequences, binomial-tail validity, and Python refinement are expressly outside the Lean development. Lean elaboration, compilation, kernel checking, runtime axiom audit, Comparator, NanoDa, and human review remain pending. The package is prepared for Palomar submission; it has not been submitted or accepted.
