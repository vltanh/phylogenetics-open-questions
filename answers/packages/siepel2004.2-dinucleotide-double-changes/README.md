# Instantaneous double changes in the dinucleotide phylo-HMM

Siepel and Haussler ask for the R2, R2S and U2S generators to admit instantaneous changes in both coordinates. The manuscript gives the nested extensions for the corresponding exchangeability and direct-rate ties and derives the conditional emissions. [Siepel and Haussler, §2.6, pp. 420–421](https://doi.org/10.1089/1066527041410472)

A ratio of pair matrices gives a signed generator lag. Its determinant expresses the lag in negative-trace units. The principal logarithm or incommensurate lags recover the normalized generator under the stated conditions. A stationary reversible generator requires one positively separated pair. With a single strand-invariant category, the first-column law and the conditional emissions determine the raw block law. The explicit commensurate example gives equal transitions at integer multiples of the reference time and different double-change rates.

Published paired-RNA models supply reversible examples with selected double substitutions. The pinned PHAST constructors use tied exchangeabilities for R2S, tied direct rates for U2S and omit distance-two entries. [Savill, Hoyle and Higgs, Table 1 and Figure 3](https://doi.org/10.1093/genetics/157.1.399), [PHAST source](https://github.com/CshlSiepelLab/phast/blob/5b206f0d21611f6d9d4da0f866f75a528381c388/src/lib/phylo/phast_subst_mods.c#L1295)

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Theorem map](docs/theorem-map.tsv), [Comparator](lean/palomar/DinucleotideChanges/comparator.json) and [formalization metadata](lean/palomar/DinucleotideChanges/formalization.yaml)
- [Standalone archive](submission/palomar-source.zip) and [checksum](submission/palomar-source.sha256)

Lean covers the coefficient counts, detailed balance, strand-invariance sufficiency, ratio cancellation, uniqueness from incommensurate samples, conditional reconstruction and the commensurate alias. The manuscript supplies tree pruning, trace normalization, matrix logarithm recovery and the shared leaf-law argument.

Run `python3 checks/verify.py`, `python3 checks/independent.py` and `python3 checks/package.py` from the package root. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`.

Adam Siepel and David Haussler posed the question. The-Anh Vu-Le directed the research for Formal Phylogenetics. OpenAI Codex contributed the model extension, proofs and reference checks.
