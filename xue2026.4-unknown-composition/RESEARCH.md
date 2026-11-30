# Selection and source record

## Why this question

The batch first investigated older indel questions in parallel. This question offered a direct route to a complete characterization and an explicit inverse, rather than an isolated conditional lemma. It is a 2026 journal question with an author preprint dating to 2024; it is not described as a decades-old problem.

The repository's main tree and prior PR inventory were checked. Existing work on `thatte2006.4` concerned critical birth–death–immigration length moments, and existing edit-normalization/GTR alignment packages were excluded. This directory addresses the distinct unknown-composition count-law question. It does not repeat the critical length reconstruction package.

## Primary source

- DOI: https://doi.org/10.1177/15578666261504447
- Author manuscript: https://arxiv.org/html/2410.09620v2
- PubMed bibliographic record: https://pubmed.ncbi.nlm.nih.gov/43042546/
- Definition 1: reset substitution, births drawn from the same reset distribution, single-site deletion, no immortal link.
- Proposition 2: explicit binary one-mer PGF.
- Section 4.2 / Appendix 7.2.1: joint unknown composition, root count and substitution attenuation. The appendix explicitly leaves its nonlinear system open.

The manuscript was checked directly on 29 November 2026. The public version's Remark 3 illustrates nonidentifiability with **zero** insertion and deletion. That boundary does not establish nonidentifiability for the paper's strictly positive insertion model; the distinction is essential here. Some displayed source formulas have typographical problems (including virtual-self-event accounting in a generator diagonal). The independent checker uses the stated biological transition rules and only actual state-changing resets.

## New observation

The authors' univariate count derivatives obscure a simple mixed derivative. The covariance of a symbol count with total length cancels the ancestral-composition term:

`K_Ni + (beta-c) E[C_i] = M beta c pi_i`.

This identifies every reset probability linearly. The remaining inverse is one positive quadratic root and linear ancestral-count recovery. The complete fibre analysis reveals exactly one rate-invisible boundary family. The same projected-count calculation applies to any alphabet, and a direct general-alphabet backward-equation certificate is included.

## Targeted novelty check

Searches checked the original authors' public publications pages and exact-title/unknown-composition/one-mer TKF queries in two search engines. No later source resolving this positive-insertion question was found. This is a bounded literature check, not an exhaustive novelty certificate. The journal article is recent, and the result should receive specialist review before a publication-priority claim.

## Remaining questions

The literal binary unknown-composition population problem is resolved by the draft, including its boundaries. Still outside this result:

- quantitative sample complexity or uniform conditioning near zero insertion or the silent fibre;
- a constrained fit for noisy empirical moments and practical finite-sample benchmarking;
- a complete stochastic-process formalization in Lean;
- long indels and non-reset substitution matrices;
- identifiability or consistency from a single increasingly long sequence;
- ancestral symbol order from one-mer counts.

The principal practical next step is constrained moment fitting with uncertainty estimates. Kernel checking and external mathematical review are the validation gates for the present result.
