# Question selection and previous-work audit

## Selected question

- ID: `vaniersel2008.7`
- Family: Perfect phylogeny and character compatibility
- Kind: theoretical
- Year: 2008
- Source: van Iersel et al., Section V (Conclusion), published p. 311
- Request: improve MPPH approximation algorithms; attain or improve the `2^(k−1)` PH(k,*) ratio.

The result targets the original general model, gives a practical algorithm through any feasibility solver, and additionally supplies a polynomial decision kernel. It was selected after older candidates already answered in the literature, previously attempted repository questions, and approaches without a clear route to original-question closure were excluded.

## Repository search

The audit combined the initial 285-PR snapshot with the refreshed 220 most recent PRs, for **362 distinct PRs** including open and closed items. Titles and full descriptions were searched. Main at base `0960bcc7ac47dc7e28b8be676aaefecac5665507`, local directories/commit information, and remote branch names were also inspected. Numeric question-ID boundaries were enforced, so `.1` was not confused with `.10`.

No attempt on `vaniersel2008.7`, its universal-approximation target, or its MPPH kernel was found. [PR #12](https://github.com/vltanh/phylogenetics-open-questions/pull/12) concerns `vaniersel2008.10` and `vaniersel2008.2`; those were excluded, not reused. Other previously attempted questions excluded during the family audit include the Gusfield 1991/2002/2010 questions, Habib 2013, local Kelk 2017.1 / Hujdurović 2018.2 / Palacios 2021.1 work, and the current team's separate questions in PRs #287, #288 and #322.

The branch audit found no prior `.7` or MPPH approximation branch. This package contains only the newly selected question, and does not edit the catalogue status to imply a published resolution.

## Literature outcome

The original question was verified in the primary paper. A direct earlier universal two-approximation or polynomial MPPH kernel was not located. See `SOURCES.md` for sources and queries. Existing feasibility algorithms and APX-hardness are stated explicitly in the paper and PR description. The result remains **Claimed**, with bounded-search novelty uncertainty and source-reviewed uncompiled proof scripts.

## Final refresh

Before packaging, the coordinating agent refreshed the latest 100 PRs, covering numbers 348–448, and repeated all-author GitHub searches for the exact question ID, MPPH and haplotyping. No new overlapping attempt was found. The only haplotyping matches were the previously excluded PR #12 and PR #50 (gusfield2002.3). This refresh supplements the 362-PR full-description audit above.
