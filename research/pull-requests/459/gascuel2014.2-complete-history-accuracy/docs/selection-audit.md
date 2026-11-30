# Selection and priority audit

Reporting date: **29 November 2026, America/Chicago**. The workspace UTC date may be 30 November. Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Question and intended direction

`questions.tsv` row `gascuel2014.2` belongs to the exact theoretical **Ancestral state and sequence reconstruction** family. It cites Gascuel and Steel (2014), *Predicting the Ancestral Character Changes in a Tree is Typically Easier than Predicting the Root State*, DOI [10.1093/sysbio/syu010](https://doi.org/10.1093/sysbio/syu010), concluding discussion p. 432. The request concerns stronger theory for complete ancestral reconstruction and prediction of changed edges.

The original [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/arxiv_predicting.pdf) was read, including the simultaneous-node discussion on p. 423 and concluding question on p. 432. The loss studied here asks whether **all** internal vertex states are correct. It is distinct from mean per-node accuracy, root-only reconstruction, marginal edge probabilities, or continuous-time stochastic maps.

## Repository exclusion audit

The parent agent centrally fetched branch heads and all pull-request head refs before candidate selection. Snapshot: **859 remote refs and 1,017 reachable commits**. The audit covered current paths and all reachable history, not merely the main checkout. Searches included exact IDs, source-author strings, complete ancestral/state/history phrases, joint reconstruction, edge prediction, and score-distribution neighbours.

Reproducible local checks include:

```sh
git for-each-ref --format='%(refname)' refs/remotes
git rev-list --all --count
git log --all --name-only --format= -- '*gascuel2014*'
git log --all --name-only --format= -- '*westesson2012*' '*patro2012.3*'
```

The `gascuel2014` path history was empty. All-state GitHub pull-request searches were independently repeated before packaging:

| Search | Result / disposition |
|---|---|
| `gascuel2014`, exact `gascuel2014.2` | No matches |
| `"complete ancestral"` | #229, #142, #21, #124; different reconstruction targets |
| `"complete history"` | #53, #345, #40, #127, #271, #125, #438, #319; read for overlap |
| `"joint reconstruction"` | #124 in the initial exact-phrase search; not this question |
| `"rare mutation"` | No match in the initial exact-phrase search |

Nearest overlap is [PR #127](https://github.com/vltanh/phylogenetics-open-questions/pull/127), concerning laws compatible with endpoint pairs of individual edges. That does not establish the Bayes probability of jointly recovering the entire hidden vector or all edge indicators. Existing Maddison score-distribution work concerns general probability/score computations; no generic score DP or local-edge framework is claimed new here. Our earlier Moutet, Yang, and Roch packages were excluded as candidates and remain in their own directories/PRs.

These are a dated audit snapshot. GitHub search and accessible refs cannot rule out every unpublished or inaccessible attempt.

## Primary literature and precise credit

| Source | What was checked | Consequence for this package |
|---|---|---|
| Gascuel–Steel 2014, DOI above | Full source, pp. 423 and 432 | Confirms simultaneous all-node question and edge-prediction intent |
| Fitch 1971, [10.2307/2412116](https://doi.org/10.2307/2412116) | Classical minimum-change recursion | Fully credited; re-proved for actual compatible assignments |
| Goldman 1990, [10.2307/2992355](https://doi.org/10.2307/2992355) | Publisher abstract/metadata; attribution through Steel–Penny 2000 | MAP/minimum-change connection is prior work |
| Steel 1993, [10.1016/0166-218X(90)90058-K](https://doi.org/10.1016/0166-218X(90)90058-K) | Full 17-page author PDF; OCR and source review, especially Theorem 7.1 pp. 256–257 and remarks pp. 258–259 | Exactly the binary score-count recurrence and topology independence are prior. The paper counts colourings, not complete-history Bayes success. It explicitly notes failure of invariance for more than two colours |
| Steel–Goldstein–Waterman 1996, [10.2307/1428164](https://doi.org/10.2307/1428164) | [Author full text](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/parsimony.pdf), p. 1053 and model discussion | Confirms Steel’s count/invariance result and later score-distribution analysis; no new claim for enumeration |
| Steel–Penny 2000, [10.1093/oxfordjournals.molbev.a026364](https://doi.org/10.1093/oxfordjournals.molbev.a026364) | [Full PDF](https://pages.stat.wisc.edu/~larget/phylogeny/steel-penny-MBE-2000.pdf), p. 842 | Explicitly credits Goldman for homogeneous symmetric binary MP/most-parsimonious-likelihood equivalence; does not give the success law |
| Steel–Penny 2005, [10.1093/acprof:oso/9780199297306.003.0009](https://doi.org/10.1093/acprof:oso/9780199297306.003.0009) | [Full author chapter](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/max_pass.pdf), OCR pp. 170–174, especially Proposition 9.5.1 | Gives unique-correct MP probability at least `1−28n max p(e)²` in an unrooted/reference-leaf convention. The sufficient square-root scale is prior; exact critical law and converses are not supplied |
| Boyko–Gontjes–Snitkin–Smith 2026, [10.1073/pnas.2528064123](https://doi.org/10.1073/pnas.2528064123) | [Primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13079920/), joint-versus-marginal definitions, methods and results | Uses joint configurations and uncertainty sampling; no exact homogeneous complete-recovery law or constant-five threshold located |

The Steel 1993 PDF is [here](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/bicoloured.pdf). Its Section 7 recurrence is precisely `W_n=W_{n−1}+2tW_{n−2}`. The current manuscript credits that identity before deriving the success recurrence. It would be incorrect to advertise the pair algebra or score generating function alone as a new result.

Search strings included `complete ancestral reconstruction probability`, `joint ancestral reconstruction homogeneous binary`, `CFN complete history recovery`, `parsimony rare mutation threshold`, `Steel Penny unique ancestral reconstruction`, and combinations of critical-window, square-root, shape independence, and parsimony score distribution. Both search engines were used; authoritative full texts were preferred over summaries. A final primary-source search through November 2026 found no exact success formula or sharp constant-five statement. This is a bounded priority search, not a proof that no equivalent observation exists elsewhere.

## Choice among fresh candidates

Gascuel 2014.2 was chosen over:

- `gascuel2014.3`: risk of duplicating standard pruning or existing compatible-edge-law results.
- `westesson2012.4`: a structural RNA extension with substantial evolutionary grammar overlap and less immediate tractable novelty.
- `patro2012.3`: a model extension whose novelty depends on birth conventions; adjacent Patro work already exists in the repository.
- `moutet2025.3`: binary unit-indel hardness might be important, but a correct reduction with alignment and block-event constraints was not within the throughput timebox.

The chosen target has a complete exact solution for an infinite model class, a fast exact evaluator, a sharp critical law, and both necessary-and-sufficient threshold criteria. The original broader question stays **Partial**.
