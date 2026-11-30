# Source and prior-work audit

Audit date: November 29, 2026 (America/Chicago). Question: `choi2020.2`, Random phylogenies.

## Repository exclusion check

The repository baseline was `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The coordinating agent fetched 308 remote refs, searched all-history paths and all-branch Markdown for `choi2020.1` and `choi2020.2`, and searched all-state GitHub pull requests for `choi2020`. No prior implementation or research package for these question identifiers was found. The catalogue row itself is the source of the task, rather than prior attempted work. This is a bounded search report, not a guarantee about unpublished work.

The audit initially considered older Yule questions, but found previous repository screening of `yule1925.2` and `.3` in `research/statistics-random-20261129:mckenzie2000.1-cherry-uncertainty/SOURCES.md`. Those candidates were excluded, and none of that preliminary work is included here.

This question's package is confined to one directory. Its checkpoint branch is [research/random-choi2020-2-logconcavity-20261129](https://github.com/vltanh/phylogenetics-open-questions/tree/research/random-choi2020-2-logconcavity-20261129/choi2020.2-pitchfork-logconcavity-correction). The first checkpoint was `85059a41bd02cef8603976e284886be155e8d663`; later commits complete the package.

## Primary source: the conjecture already contains its counterexample

K. P. Choi, A. Thompson and T. Wu (2020), *On cherry and pitchfork distributions of random rooted and unrooted phylogenetic trees*, Theoretical Population Biology **132**, 92–104.

- [DOI](https://doi.org/10.1016/j.tpb.2020.02.001)
- [Accepted manuscript at the University of East Anglia](https://ueaeprints.uea.ac.uk/id/eprint/74353/2/unrooted_TPB_Rev_20200120.pdf)

The following are precise source locations in that manuscript:

| Location | What is established there | Use here |
| --- | --- | --- |
| Section 2.2, manuscript p. 4 | The unrooted pitchfork variable Aₙ is defined for n ≥ 6. | Six leaves are in the stated domain. |
| Equation (2), manuscript p. 4 | Joint masses at (A₆,B₆) = (2,2), (0,3) are (4/5,1/5) under YHK and (6/7,1/7) under PDA. | The marginal laws already give the counterexample. |
| Section 2.2 | YHK growth chooses pendant edges; PDA growth chooses all edges. | Grounds the independent literal seven-edge reconstruction. |
| Section 2.4, manuscript p. 6 | Log-concavity is the ordinary adjacent-lattice inequality. | The zero at pitchfork count one cannot be discarded. |
| Section 6, manuscript p. 24; journal p. 104 | The concluding conjecture covers rooted and unrooted pitchfork distributions under both models, without an n ≥ 7 exception. | The literal catalogue statement is false. |
| Joint growth recurrences in Sections 3 and 4 | Transition probabilities for unrooted pitchfork and cherry counts. | Exact finite checks for n = 6,…,100; no claim of a proof for n ≥ 7. |

**Credit and scope:** the six-leaf probability laws were answered in the literature in 2020. The conclusion about log-concavity is an immediate consequence. This package records a catalogue correction and proof draft; it does not claim that those probabilities or the basic missing-middle argument are novel. The authors have not been contacted and have not endorsed this interpretation or package.

## Related work and bounded literature search

T. Wu and K. P. Choi (2016), *On joint subtree distributions under two evolutionary models*, Theoretical Population Biology **108**, 13–23. [DOI](https://doi.org/10.1016/j.tpb.2015.11.004); [bibliographic record](https://pubmed.ncbi.nlm.nih.gov/26607430/). This is background on rooted subtree distributions, not a resolution of the repaired unrooted conjecture.

*On asymptotic joint distributions of cherries and pitchforks for random phylogenetic trees* (2021), Journal of Mathematical Biology. [DOI](https://doi.org/10.1007/s00285-021-01667-2); [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC8460594/). Its asymptotic results do not establish exact finite-size log-concavity. A normal limit would not by itself imply the required inequalities for every finite n.

Searches included the exact paper title, the authors together with `pitchfork log-concavity`, `"pitchfork" "log-concave" "six"`, `"pitchfork" "log-concavity" "conjecture"`, `"pitchfork distributions" "n ≥ 7"`, and author/title variants with years 2021–2026. No separate published correction or proof of the modified n ≥ 7 conjecture was located. This absence is not a novelty claim: the counterexample's complete numerical content is already in the primary source.

## Formalization sources and limits

The directory structure follows [`fischer2025-perfect.3-fixing-taxon-extremum`](https://github.com/vltanh/phylogenetics-open-questions/tree/0960bcc7ac47dc7e28b8be676aaefecac5665507/fischer2025-perfect.3-fixing-taxon-extremum). It pins the same Lean and Mathlib versions. The copied [official v0.4 metadata schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json) is included for reproducible validation.

The eight numbered paper results are matched to eight Lean targets. The local graph model is literal, not an assumption that the required probability law holds. General graph equivalence and the full random-tree construction remain background and are expressly identified in the paper and metadata. Lean compilation, kernel axiom inspection, Comparator and Nanoda execution were not performed; the source draft must not be described as kernel-verified.
