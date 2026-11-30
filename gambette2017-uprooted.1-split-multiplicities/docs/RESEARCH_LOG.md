# Selection and research log

Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The question list, every fetched remote branch's top-level directories, and the first 100 current PRs were screened for overlap. The primary question `gambette2017-uprooted.1` had no existing directory or PR. The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`.

## Priority and parallel work

Old untouched candidates were considered first. Nodal diameters (2009), Asano's network distance algorithms (2012), and LST geometry (2016) were delegated separately. The coordinating track investigated the 2017 multiset-equivalence question because it admits a broad reconstruction characterization.

| Candidate | Decision and established facts | Remaining issue |
|---|---|---|
| `cardona2009-metrics2.1/.2` | Parked after a bounded attempt. The source's nodal metric uses directed LCSA-to-leaf lengths, not ordinary leaf-path distance. Opposite rooted caterpillars suggest the exact binary-tree formula `(n^3-7n+6)/3`; enumeration through seven leaves agrees. This is exploratory evidence and is not a theorem of this paper. | An all-shape extremal proof; TCTC networks need a separate argument. |
| `asano2012.6` | Excluded: the source authors' 2012 follow-up records Guillemot/Gambette's reduction from k-Consecutive Ones giving NP-hardness. | Do not republish known hardness as a new result. |
| `asano2012.2` | Excluded: existing PR #10 already gives certified cross-order interval fingerprints and rectangle-count verification. | Avoid duplicate work; the separate agent pivoted to the μ half of `.3`. |
| `huber2015-spaces.1` | Excluded: existing PRs #6/#18 address largest LST neighborhoods. | Not part of this batch. |
| `huber2015-spaces.2/.9` | Parked: a displayed-tree projection fails locally when the deleted cycle edge meets a swapped port. A generic rewrite-entropy route would need a real encoding theorem. | Exact isometry/diameter proofs were not obtained. The separate agent pivoted to `janssen2021.1`. |
| `gambette2017-uprooted.1` | Chosen: actual bond contraction identity, complete independent multiplicity choices, reconstruction, fibre count and distance. | Graph-class bridge formalization and specialist novelty review; broader level-two and minimum-support questions remain separate. |

## Primary-source audit

- [Gambette–Huber–Scholz, 2017](https://doi.org/10.1007/s11538-017-0318-x), [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC5552900/): exact minimal-cut convention, operations R1/R2, Corollary 2 and the explicitly posed multiset question.
- Source-author follow-up on [minimum spread](https://phylonetworks.blogspot.com/2012/10/an-open-question-about-computational.html): the Asano route was already answered.
- [PR #10](https://github.com/vltanh/phylogenetics-open-questions/pull/10): existing Asano `.2` work.
- Searches for one-nested multiset split equivalence and split multiplicities did not identify a later complete theorem. A source-author statement promises treatment elsewhere, so absence in search results is not a proof of novelty.

## Rejected shortcuts

- Contracting pendant bridges would destroy labelled leaves and gives a false characterization.
- Recomputing eligible edges after each contraction is unsafe: an originally tree-to-tree bridge may acquire a cycle endpoint while still carrying a unique split cut.
- Assuming the desired graph profile inside a representation certificate would not prove the graph-to-coordinate bridge. The Lean library instead constructs quotient vertices, proves walk/cut preservation, counts actual bonds, and derives the decoder input.
- Treating four-taxon or other bounded enumerations as the proof of the unrestricted result is not justified. The tests are supplementary.
