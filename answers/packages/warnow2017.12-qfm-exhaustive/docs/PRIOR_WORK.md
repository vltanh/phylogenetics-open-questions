# Source and prior work

[Warnow, Chapter 10](https://doi.org/10.1017/9781316882313.012), Section 10.5.3 on p. 251, asks whether QFM returns the true unrooted binary topology from its full set of induced quartets. The question distinguishes the PAUP* modification.

[Reaz, Bayzid and Rahman](https://doi.org/10.1371/journal.pone.0104008) describe the recursive restriction and join on pp. 8–9, the score on p. 10, and initialization, locking and rollback on pp. 11–12. The example in Table 3 uses the first occurrence of the largest positive gain. The analysis here allows any maximum in that case. Table 4 and its accompanying text return the starting cut when the maximum gain is zero. A sorted frequency scan seeds opposite sides with the displayed pairs of the first record. The model permits any feasible starting cut above four leaves.

[Davidson et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC4603753/), Theorem 2, and [Mahbub et al.](https://doi.org/10.1093/bioinformatics/btab428), Section 2.1, Theorem 1, use compatibility-tree recovery as an assumption in consistency results. The finite bounds concern this deterministic property on complete inputs. They leave recovery at unbounded input size open.

[Mim et al.](https://doi.org/10.1093/bioinformatics/btad332) describe QFM-F and QFM-FI. The [C++ rollback loop](https://github.com/sharmin-mim/qfm_java/blob/990507a4a6c82d49faff2922b6a753b10f98adba/qfm_reaz_et_al/QFMstr.cpp#L699-L728) can keep a last maximum even at zero gain. Claims here use the no-gain return rule illustrated in the 2014 paper.

[The catalogue's sampled QFM experiments](../../king2003.2-bounded-distance-reconstruction/docs/RESEARCH_CHECKPOINT.md) illustrate single-transfer local maxima. Example 6 of the [manuscript](paper.pdf) gives a reachable start and verifies escape under every full-pass tie choice.
