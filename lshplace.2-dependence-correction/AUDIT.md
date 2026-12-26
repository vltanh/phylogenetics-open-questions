# Research and prior-work audit

**Question:** `lshplace.2`, General placement, dated 2013 in `questions.tsv`.

**Decision:** pursue a Partial theoretical correction of the distance local-search phase. Do not open a separate result for `lshplace.1`: the original author's thesis already develops the likelihood-based local search requested there.

**Audit completed:** November 30, 2026. This is a documented search record, not a guarantee that no unindexed or differently phrased result exists.

## Repository coverage

The starting main-tree snapshot was `0960bcc7ac47dc7e28b8be676aaefecac5665507`. All 309 fetched remote references were included in the content search; all reachable history was included in the filename and commit-message searches. The worktree's new, untracked directory was not part of that historical search.

| Search | Outcome |
| --- | --- |
| All historical filenames containing `lshplace`, `brown2013`, or `truszkowski` | No match |
| All commit subjects containing `lshplace`, case insensitive | No match |
| Content of all fetched remote refs, excluding the question catalogue, bibliography, and root README; pattern for `lshplace.2`, ancestral-error/dependence wording, and `Brown and Truszkowski` | One unrelated coalescent sentence in `astral-iii.1-size-dependent-contraction/docs/paper.tex`; inspected and excluded |
| GitHub PR search, repository scoped, state `all`, query `lshplace` | No result |
| GitHub issue search, repository scoped, query `lshplace` | No result |
| GitHub PR search, state `all`, query `"ancestral" "dependence"` | Only [PR 158](https://github.com/vltanh/phylogenetics-open-questions/pull/158), about TKF91 indirect alignment; unrelated to placement or this score |

The locally reproducible search uses `git log --all --format= --name-only`, `git log --all --oneline --regexp-ignore-case --grep=lshplace`, and `git grep` over `git for-each-ref --format=%(refname) refs/remotes`. The broader content regular expression was `lshplace[.]?[ _-]?2|ancestral.{0,35}(error|dependence)|Brown and Truszkowski`. Catalogue entries themselves are not research attempts. No matching prior repository approach was found.

## Primary sources examined

| Source and locator | What it establishes | Effect on this project |
| --- | --- | --- |
| Brown and Truszkowski, [LSHPlace, 2013, §§3.3–3.4](https://psb.stanford.edu/psb-online/proceedings/psb13/brown.pdf), [DOI](https://doi.org/10.1142/9789814447973_0031) | Marginal maximum-likelihood ancestral reconstruction; the three-distance pendant score; dependence is ignored in that phase and left for future work | Exact target model and score for the obstruction |
| Brown and Truszkowski, [Fast phylogenetic tree reconstruction using locality-sensitive hashing](https://arxiv.org/abs/1111.0379), May 2012 version, §3.4 and §§4.1, 4.3 | Errors can depend on mutations along paths; independence checks and three-way reconstructions are already developed | Path dependence itself is prior art; do not present the general phenomenon as new |
| Truszkowski, [Fast Algorithms for Large-Scale Phylogenetic Reconstruction, 2013](https://uwspace.uwaterloo.ca/items/c63aa2a9-0141-438a-9115-b59ee9690100), [full thesis](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/db977892-fd82-4dbc-b82b-7bbfe16cfb93/content), Ch. 4, printed pp. 75–89 | Gives the path-dependent-error explanation, `CheckErrorIndependence`, and three-way reconstruction framework | Confirms that the authors already understood the broad dependence problem |
| Same thesis, Ch. 5, printed pp. 105–110 | Describes three-way likelihood information, a likelihood local-search phase and LSHPlace2; the distance phase still explicitly leaves dependence untreated | `lshplace.1` is substantially answered in this literature; `.2` remains the target of the present limited correction |
| Roch, [Toward Extracting All Phylogenetic Information from Matrices of Evolutionary Distances](https://people.math.wisc.edu/~roch/research_files/extracting.pdf), Science 327 (2010), 1376–1379, [DOI](https://doi.org/10.1126/science.1182300) | Linear ancestral reconstruction and distance averaging | Credit averaging and calibration as established methods; novelty is not assigned to their basic algebra |
| Roch, [Phase Transition in Distance-Based Phylogeny Reconstruction](https://arxiv.org/abs/1108.5781) | Expanded treatment of the distance-averaging/reconstruction program | Related theoretical context; not a proof of the precise placement statements developed here |
| Hoeffding, [Probability inequalities for sums of bounded random variables](https://doi.org/10.1080/01621459.1963.10500830), JASA 58 (1963), 13–30 | Concentration of independent bounded observations | Explicit external ingredient for the finite-data coverage bound, not re-proved in Lean |
| Hasan et al., [Distance-Based Phylogenetic Placement with Statistical Support](https://www.mdpi.com/2079-7737/11/8/1212), Biology 11 (2022), 1212 | Statistical support for least-squares phylogenetic placement | Nearby support literature; the present certificate is for calibrated CFN directional correlations, not a new generic concept of placement support |

The proceedings' [official contents page](https://psb.stanford.edu/psb-online/proceedings/psb13/) confirms LSHPlace's pages 310–319. Search snippets with neighboring papers' page ranges were not adopted.

## Literature-search coverage and conclusion

Searches covered the original paper, its preceding reconstruction work, the author's thesis, distance averaging, and later placement support work. Explicit follow-up queries included:

- `"LSHPlace" "dependence"`
- `"LSHPlace" "dependencies"`
- `"LSHPlace" "reconstruction errors"`
- `"LSHPlace" "counterexample"`
- `"phylogenetic placement" "directional" "correlation"`
- `"phylogenetic placement" "ancestral" "calibration"`

Both available search engines were used, with primary texts inspected for the decisive claims. Broad “calibration” queries mostly returned unrelated fossil/time calibration and were not treated as evidence about this problem. No exact prior statement of the uniform copying condition together with the strict local-score reversal, or of this calibrated open-edge classification for arbitrary positive directional masses, was found. This supports drafting the result for review; it does not certify priority.

## What is already answered and what is only partial

**Answered in relevant literature:** the suggestion to add a likelihood local-search phase (`lshplace.1`) is implemented and discussed in the 2013 thesis. The general danger of path-dependent reconstruction errors and the use of three-way independent reconstructions also predate the present draft. Linear weighted ancestral features are established prior art.

**Developed in this draft:** a concrete all-size obstruction for the exact original distance score; the sharp uniform-message copying threshold; a calibrated interior-coordinate classification on a true CFN backbone; and deterministic intervals with a full-scan implementation. These give a Partial response to `.2`. The manuscript does not claim that the authors' likelihood refinement has the same failure, that every actual LSHPlace run visits the two critical candidates, or that all versions of LSHPlace remain uncorrected.

## Alternatives examined and parked

| Direction | What was established / reason not to use it as the main result |
| --- | --- |
| A generic covariance correction for two endpoint errors | Such an identity alone would only rewrite the problem and would not give a practical correction or characterize when the original score fails. |
| Assuming the two endpoint-error indicators are independent | Insufficient: in the copying family the leaf endpoint has constant zero error, yet correlation with the query path changes the score. Stronger topological separation in the authors' earlier work must be distinguished. |
| Replacing full-reference hard calls with arbitrary side-specific hard calls | No universal monotonicity bound follows just from calling a feature an ancestral estimate. Nonnegative linear averages supply the exact exponential inequality used in the corrected method. |
| Completing `lshplace.1` anew | Stopped after finding the thesis's likelihood-search treatment; this would repeat prior literature. |
| Claiming a sublinear complete LSH query algorithm | The calibration certificate is sound on any examined candidate set, but it does not prove that hashing includes the true edge. A complete linear scan is supplied instead. |
| Claiming a full heterogeneous GTR/rate-mixture extension | A known homogeneous eigencontrast with exact exponential covariance would satisfy the same algebra after rescaling. A complete model bridge and usable unknown-parameter calibration are not provided, so no such theorem is claimed. |

## Next work with the highest expected value

Integrate the certificate into the local stage and compare it against the original distance score and thesis likelihood refinement. Then address estimated backbone calibration or prove a candidate-inclusion condition. Quantifying how the true-edge interior margin and the minimum positive correlation control the required sequence length is another natural sharpening; no explicit recovery sample-complexity bound is claimed in this package. These steps would move the Partial theorem toward the original authors' practical placement goal without relying on unproved independence assumptions.
