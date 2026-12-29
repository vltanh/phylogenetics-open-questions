# Selection and repository-history audit

Audit date: 29 November 2026. Starting main commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The coordinating agent fetched all visible remote branches and inspected the PR inventory; the child agent independently searched open and closed PRs and read the relevant prior descriptions and source.

## Selected question

`nipperess2013.4`, family **Phylogenetic metagenomics**, year 2013, theoretical:

> Extend the rarefaction formulae for PD to the 'unconditional variance' formulation of Colwell et al. (2012).

The exact question ID, "Colwell", and the relevant "unconditional" search returned no prior repository approach to this question. Generic search hits about unrelated unconditional mathematical statements were inspected and excluded. Main-tree files and `drafts.tsv` had no matching work. We use one question directory and leave global catalogues untouched.

The problem is long-standing, has a clear finite statistical target, and permits both an explicit algorithm and an impossibility boundary. It is therefore selected ahead of broad engineering requests without a sharp theorem.

## Avoided repository duplicates

| Candidate | Evidence | Decision |
|---|---|---|
| `mccoy2013.1` | PR #7 develops exact means/bias/depth behavior; PR #62 and PR #67 derive conditional covariance/variance and tails. | Excluded; do not repeat BWPD work. |
| `nipperess2013.1` | PR #138 and PR #161 address nonlinear Hill rarefaction on clock and nonclock trees. | Excluded. |
| `nipperess2013.2` | PR #160 characterizes rarefaction spectra and measurement thresholds. | Excluded. |

Links: https://github.com/vltanh/phylogenetics-open-questions/pull/7 ; https://github.com/vltanh/phylogenetics-open-questions/pull/62 ; https://github.com/vltanh/phylogenetics-open-questions/pull/67 ; https://github.com/vltanh/phylogenetics-open-questions/pull/138 ; https://github.com/vltanh/phylogenetics-open-questions/pull/160 ; https://github.com/vltanh/phylogenetics-open-questions/pull/161 .

The generic labelled-subset splitting lemma is reused from the earlier work with attribution. That lemma is infrastructure, not another claimed answer to an excluded question.

## Older candidates already addressed in literature

- `amphora.1`: ZORRO provides probabilistic positional-homology assessment and AMPHORA2 incorporates fully automated masking. Sources: Wu et al., PLoS ONE (2012), https://doi.org/10.1371/journal.pone.0030288 ; AMPHORA2, https://doi.org/10.1093/bioinformatics/bts079 , Table 1 and Section 2.2. Excluded as a priority target; no new result is claimed here.
- `munch2008-barcoding.2`: PROTAX explicitly models unknown/unsampled taxa and reference uncertainty, https://doi.org/10.1093/bioinformatics/btw346 . This is a model-based answer to the proposed statistical correction; it does not guarantee model-free calibration for every population. Excluded from this batch.

These exclusions are supplied by the coordinating agent's primary-source audit. The selected problem itself is also partially answered in literature: Chao et al. (2015) supply bootstrap unconditional variance. `SOURCES.md` explains exactly what the new draft adds.

## Scope decision

Result status is **Partial**, because the fixed-reference iid model does not encompass all biological or tree-inference uncertainty. Within that model the draft gives a full exact unbiasedness result and a sharp universal threshold. It does not present routine finite sums alone as an unrestricted biological solution or claim that no biased estimator is possible above the threshold.
