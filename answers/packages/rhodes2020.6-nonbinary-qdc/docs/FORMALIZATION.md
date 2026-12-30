# Proof map

The labels refer to the [manuscript](paper.tex). The [proof dependencies](paper_routes.tsv) list the results cited by each proof.

## A sharp confidence cutoff for nonbinary quartet distance consensus

The proof covers sharp local and family calls, finite probability transfer, deterministic eventual recovery and a directional Hoeffding bound with heterogeneous observations and known bias. The multispecies coalescent marginal law, missing-data conditioning, Borel–Cantelli argument, nonbinary tree metrization, decoder and numerical routines are external inputs or manuscript deductions.

Check the strict threshold, midpoint equality, the sign used in each major or minor tail and the absence of a cross-quartet independence assumption. Exact tree enumeration, direct edge weights and rational upper radii test the algorithm.

[Challenge](../lean/palomar/NonbinaryQDC/Challenge.lean) · [Solution](../lean/palomar/NonbinaryQDC/Solution.lean) · [Comparator](../lean/palomar/NonbinaryQDC/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| thm:local | [`NonbinaryQDCChallenge.star_probability`](../lean/palomar/NonbinaryQDC/Solution.lean#L13) |
| thm:local | [`NonbinaryQDCChallenge.resolved_probability`](../lean/palomar/NonbinaryQDC/Solution.lean#L16) |
| thm:local | [`NonbinaryQDCChallenge.star_no_call`](../lean/palomar/NonbinaryQDC/Solution.lean#L20) |
| thm:local | [`NonbinaryQDCChallenge.resolved_calls_sound`](../lean/palomar/NonbinaryQDC/Solution.lean#L24) |
| thm:local | [`NonbinaryQDCChallenge.resolved_exact_calls`](../lean/palomar/NonbinaryQDC/Solution.lean#L29) |
| thm:local | [`NonbinaryQDCChallenge.model_calls_sound`](../lean/palomar/NonbinaryQDC/Solution.lean#L34) |
| thm:local | [`NonbinaryQDCChallenge.exact_calls`](../lean/palomar/NonbinaryQDC/Solution.lean#L39) |
| thm:family | [`NonbinaryQDCChallenge.family_calls_sound`](../lean/palomar/NonbinaryQDC/Solution.lean#L45) |
| thm:family | [`NonbinaryQDCChallenge.family_exact_calls`](../lean/palomar/NonbinaryQDC/Solution.lean#L51) |
| thm:family | [`NonbinaryQDCChallenge.family_decoder_exact`](../lean/palomar/NonbinaryQDC/Solution.lean#L58) |
| thm:sharp | [`NonbinaryQDCChallenge.midpoint_probability`](../lean/palomar/NonbinaryQDC/Solution.lean#L66) |
| thm:sharp | [`NonbinaryQDCChallenge.midpoint_indistinguishable`](../lean/palomar/NonbinaryQDC/Solution.lean#L70) |
| thm:sharp | [`NonbinaryQDCChallenge.midpoint_coordinate_distances`](../lean/palomar/NonbinaryQDC/Solution.lean#L75) |
| thm:sharp | [`NonbinaryQDCChallenge.no_robust_classifier`](../lean/palomar/NonbinaryQDC/Solution.lean#L80) |
| thm:prob | [`NonbinaryQDCChallenge.eventMass_union_bound`](../lean/palomar/NonbinaryQDC/Solution.lean#L86) |
| thm:prob | [`NonbinaryQDCChallenge.weighted_decoder_failure_bound`](../lean/palomar/NonbinaryQDC/Solution.lean#L91) |
| thm:prob | [`NonbinaryQDCChallenge.weighted_table_failure_bound`](../lean/palomar/NonbinaryQDC/Solution.lean#L103) |
| thm:eventual | [`NonbinaryQDCChallenge.eventual_family_recovery`](../lean/palomar/NonbinaryQDC/Solution.lean#L114) |
| thm:sampling | [`NonbinaryQDCChallenge.directional_calls`](../lean/palomar/NonbinaryQDC/Solution.lean#L128) |
| thm:sampling | [`NonbinaryQDCChallenge.one_sided_average`](../lean/palomar/NonbinaryQDC/Solution.lean#L134) |
| thm:sampling | [`NonbinaryQDCChallenge.directional_sound`](../lean/palomar/NonbinaryQDC/Solution.lean#L143) |
| thm:sampling | [`NonbinaryQDCChallenge.simultaneous_sampling`](../lean/palomar/NonbinaryQDC/Solution.lean#L148) |
| thm:sampling | [`NonbinaryQDCChallenge.sampling_bound`](../lean/palomar/NonbinaryQDC/Solution.lean#L163) |
