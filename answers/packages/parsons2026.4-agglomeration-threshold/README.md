# How quartet agglomeration shifts the consistency threshold under DLCoal

The comparison is between counting every accepted quartet and counting each anchor-LCA class once. [Parsons et al., version 2, pp. 7 and 13](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2).

For the balanced DLCoal quartet at fixed loss and terminal widths, when the interior lengths scale as the square of the duplication rate, the leading contrast has a species-coalescence term and a pairing-dependent duplication term. The agglomerated bias coefficient is (8/675), which is (4/15) of the exclusion-only coefficient (2/45). Strict thresholds determine consistency in this regime. A certified positive-loss model lies between the two thresholds. Its true split wins under the agglomerating objective and loses under exclusion-only scoring. Equality at the leading threshold remains undecided.

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact rational finite-model certificate](checks/verify.py).
- [Lean definitions](lean/AnchorThreshold/Defs.lean), [Lean proofs](lean/AnchorThreshold/Main.lean), and [standalone Lean source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
```

The checker obtains outward rational enclosures of the finite-model contrasts. The Lean proofs establish the rearrangement inequality, bias ratio, strict phase inequalities, transfer of strict limiting signs and the scalar separator threshold. The DLCoal coupling and contrast limit are derived in the manuscript.
