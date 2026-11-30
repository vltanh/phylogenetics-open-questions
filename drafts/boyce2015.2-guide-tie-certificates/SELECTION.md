# Alignment quality selection audit

Audit date: 2026-11-29 (America/Chicago). Repository: [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions). Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository coverage

The catalogue contains 106 Alignment quality entries, including 45 marked theoretical. The screening checked the main tree, 309 remote references, 15,076 historical file paths, and all 286 pull requests then returned across open and closed states. Matching used question identifiers and candidate method/author names. This establishes the recorded repository search result; unpublished work and unpushed branches are not visible.

Three questions are excluded because the repository already has research packages:

- `ahola2006.2`: [PR #110](https://github.com/vltanh/phylogenetics-open-questions/pull/110), weighted maxZ.
- `dress2008.4`: [PR #106](https://github.com/vltanh/phylogenetics-open-questions/pull/106), Noisy circular ordering.
- `misfits.1`: [PR #122](https://github.com/vltanh/phylogenetics-open-questions/pull/122), all-root MISFITS optimization.

## Selected work and order

1. **`boyce2015.2` (2015): first research priority.** An exact warning for harmful UPGMA ties can apply across arbitrary data-set sizes and produce explicit conflicting-clade certificates. The theorem concerns the binary guide hierarchy; actual profile-alignment output remains a separate question. Existing clustering tie and commuting-merge literature is credited.
2. **`psar.4` (2011): second research priority.** The published sampler deduplicates its alignments. A probability-weighted score must therefore account for inclusion probabilities and the actual sampling design. The package separates known survey-sampling identities from the source-specific audit, impossibility witness, and proposed correction.
3. **`misof2009.5` (2009): literature resolution.** ALISCORE v2 already implements the requested comparison between two specified sequence groups. The package records that answer and formalizes the aggregation issue; it does not claim discovery of that functionality.

The research tasks were performed in parallel. Every selected question had no matching prior question directory or pull request at screening time. Each PR changes one question directory only.

## Other literature findings

- `misof2009.6`: [Equivalent Indels (2013)](https://doi.org/10.1371/journal.pone.0062803) and [UPS-indel (2017)](https://doi.org/10.1038/s41598-017-14400-1) already handle single-indel placement ambiguity. The broader problem of interacting gaps in MSAs was not declared solved.
- `zorro.1`: [Divvier (2019)](https://doi.org/10.1093/molbev/msz142) implements within-column homology clusters and preservation of high-confidence subgroups, directly addressing the proposed local-accuracy direction.
- `misof2009.4`: ALISCORE v2 documents duplicate/subset-sequence handling and tree-based comparisons; this is related progress, not a verified complete answer to every maximally-divergent-clustering formulation.

Primary sources examined for the selected and replacement candidates include the [ALISCORE v2 manual](https://bonn.leibniz-lib.de/dateien/atoms/files/aliscore_v.2.0_manual_0.pdf), [PSAR paper](https://doi.org/10.1093/nar/gkr334), [PSAR source](https://github.com/ma-compbio/PSAR/tree/5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e), and [Boyce et al. (2015)](https://doi.org/10.1186/s13015-015-0057-1). Each question package gives its own detailed literature audit.

## Full theoretical-entry repository screen

“No matching prior package” is a repository result, not a claim that the question is still open in the literature. Literature checking was concentrated on candidates relevant to selection rather than claimed complete for all 45 entries.

| Question | Year | Repository screening result |
|---|---:|---|
| `balibase3.1` | 2005 | No matching prior package |
| `ahola2006.2` | 2006 | [PR #110](https://github.com/vltanh/phylogenetics-open-questions/pull/110) |
| `perrodou2008.3` | 2008 | No matching prior package |
| `dress2008.3` | 2008 | No matching prior package |
| `dress2008.4` | 2008 | [PR #106](https://github.com/vltanh/phylogenetics-open-questions/pull/106) |
| `misof2009.4` | 2009 | No matching prior package |
| `misof2009.5` | 2009 | No matching prior package |
| `misof2009.6` | 2009 | No matching prior package |
| `misof2009.7` | 2009 | No matching prior package |
| `landan2009.1` | 2009 | No matching prior package |
| `penn2010.1` | 2010 | No matching prior package |
| `penn2010.2` | 2010 | No matching prior package |
| `bmge.1` | 2010 | No matching prior package |
| `dickson2010.1` | 2010 | No matching prior package |
| `misfits.1` | 2011 | [PR #122](https://github.com/vltanh/phylogenetics-open-questions/pull/122) |
| `psar.3` | 2011 | No matching prior package |
| `psar.4` | 2011 | No matching prior package |
| `psar.5` | 2011 | No matching prior package |
| `zorro.1` | 2012 | No matching prior package |
| `kececioglu2013.3` | 2013 | No matching prior package |
| `redelings2014.1` | 2014 | No matching prior package |
| `redelings2014.4` | 2014 | No matching prior package |
| `redelings2014.5` | 2014 | No matching prior package |
| `redelings2014.6` | 2014 | No matching prior package |
| `herman2015.1` | 2015 | No matching prior package |
| `herman2015.2` | 2015 | No matching prior package |
| `guidance2.1` | 2015 | No matching prior package |
| `guidance2.2` | 2015 | No matching prior package |
| `boyce2015.1` | 2015 | No matching prior package |
| `boyce2015.2` | 2015 | No matching prior package |
| `katoh2016.2` | 2016 | No matching prior package |
| `katoh2016.6` | 2016 | No matching prior package |
| `katoh2016.8` | 2016 | No matching prior package |
| `katoh2016.10` | 2016 | No matching prior package |
| `ezawa2016-characterization.1` | 2016 | No matching prior package |
| `ezawa2016-characterization.3` | 2016 | No matching prior package |
| `ezawa2016-characterization.4` | 2016 | No matching prior package |
| `ezawa2016-characterization.5` | 2016 | No matching prior package |
| `ezawa2016-characterization.6` | 2016 | No matching prior package |
| `rnacontest.1` | 2020 | No matching prior package |
| `perera2021.1` | 2021 | No matching prior package |
| `perera2021.2` | 2021 | No matching prior package |
| `serok2026.6` | 2026 | No matching prior package |
| `serok2026.8` | 2026 | No matching prior package |
| `serok2026.10` | 2026 | No matching prior package |
