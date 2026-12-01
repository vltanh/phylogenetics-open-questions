# Selection and source record

## Why this question

The batch first investigated older indel questions in parallel. This question offered a direct route to a complete characterization and an explicit inverse, rather than an isolated conditional lemma. It is a 2026 journal question with an author preprint dating to 2024; it is not described as a decades-old problem.

The repository's main tree and prior PR inventory were checked. Existing work on `thatte2006.4` concerned critical birth–death–immigration length moments, and existing edit-normalization/GTR alignment packages were excluded. This directory addresses the distinct unknown-composition count-law question. It does not repeat the critical length reconstruction package. The continuation credits that prior work and the original paper’s Theorem 2, then composes length recovery with the new composition inverse inside this same question/PR.

## Primary source

- DOI: https://doi.org/10.1177/15578666261504447
- Author manuscript: https://arxiv.org/html/2410.09620v2
- PubMed bibliographic record: https://pubmed.ncbi.nlm.nih.gov/43042546/
- Definition 1: reset substitution, births drawn from the same reset distribution, single-site deletion, no immortal link.
- Proposition 2: explicit binary one-mer PGF.
- Theorem 2 / Proposition 1 / Section 4.1: three-length-moment identification already established off criticality; credited, not claimed as a new theorem of identification.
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

The principal practical next step is constrained moment fitting with uncertainty estimates. The pinned build and default-kernel verification are recorded in [VERIFICATION.md](VERIFICATION.md).

## Continuation: removing known indel inputs

The source was revisited and its existing Theorem 2 checked directly. From the actual family length PGF `((1+(beta-c)s)/(1-cs))^M`, its first three factorial cumulants are `M beta`, `M(c^2-(beta-c)^2)` and `2M(c^3+(beta-c)^3)`. They imply the simple identity `2K3/ell-3(K2/ell)^2=beta^2`, selecting a unique positive beta and then c and M. Scaled birth and death follow by a logarithm, with the explicit critical branch `birth=death=c`.

This step strengthens the current question by removing all known mutation and ancestral-length inputs. It is not presented as discovering three-moment length identification: that result is already in Xue–Legried–Fan. [Prior PR #42](https://github.com/vltanh/phylogenetics-open-questions/pull/42) also treats related critical length inversion in a birth–death–immigration model and is credited. No second PR or new question ID is created for this continuation.

The new Lean development proves the actual cubic jet product, regular inverse, scaled-rate formulas, and a joint fibre theorem for arbitrary unequal-length roots. The empty ancestor and sole positive-insertion substitution-silent family are separated. The reference inverse checks the rational/algebraic data and integer counts exactly. An independent birth/death generator calculation verifies cubic moments without using the displayed PGF formulas, including zero deletion, criticality and near-criticality.

## Zero-insertion continuation and intended full-sequence direction

The coordinating agent derived and wrote the exact two-slope third-moment inverse at zero insertion, together with a complete scalar/binary fibre theorem and a mixed-alphabet theorem. The integrating agent independently source-reviewed those proofs and added exact family, no-reset and endpoint PGF certificates. Exact convolution of 600 joint binary-count laws produced 20,550 pair comparisons agreeing with the full classification, including 740 nontrivial collisions; 300 mixed-root inverse cases passed. These are supplementary finite checks, not the unrestricted proof.

The zero-insertion alphabet corollary retains its explicit assumption that both ancestral count vectors are nonmonochromatic. The monochromatic family PGF exposes its confounding separately. No noisy estimator or all-boundary executable inference interface is claimed.

The original Theorem 1 requires known composition for ordered-root recovery; Theorem 4 supplies that reconstruction once composition and scaled mutation parameters are known. On the original strict-positive, full-support and noncritical binary domain, our count inverse removes the missing composition input, so the published full-sequence conclusion now follows without it. This is an explicitly cited consequence of existing ordered reconstruction, not a claim that counts reveal order or that the finite-jet Lean development formalizes the published order theorem.
