# Research and novelty record — spin.2

## Selection and repository audit

Audit date: 2026-11-29 (user's local date). Base main commit:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The coordinating agent examined the main tree/history, remote branch names and
all 286 then-existing pull requests, including closed and merged PRs. Exact
`spin.2`/`spin.3` searches found no prior attempt. Broad SPIn searches found only
unrelated use of the word “spin” in PR #131's CFN quartet model. That package
addresses Cavender 1978 sequential topology evidence using a specific two-site
experiment; this one addresses global nucleotide-state symmetry of arbitrary
taxon patterns. It does not modify or extend that prior question.

`jaffe2020.1` was excluded because PR #191 already treats it. The root's complete
family selection record is included in `SELECTION_AUDIT.md`.

## Primary literature examined

1. Kedzierska, Drton, Guigó, Casanellas (2012), *SPIn: Model Selection for
   Phylogenetic Mixtures via Linear Invariants*, DOI
   https://doi.org/10.1093/molbev/msr259. The source suggests larger-taxon
   sampling-based inference; linear pattern equalities and model-selection
   criterion are existing work. Publisher PDF and indexed full-text extracts
   were consulted. A direct publisher HTML open redirected unsuccessfully;
   source excerpts and the accessible paper representation were used instead.
2. Casanellas, Fernández-Sánchez, Kedzierska (2012), *The space of phylogenetic
   mixtures for equivariant models*, https://doi.org/10.1186/1748-7188-7-33,
   https://arxiv.org/abs/1110.0920. Global nucleotide-permutation orbits and the
   linear mixture-space interpretation are prior work. We keep linear span and
   stochastic convex membership distinct.
3. Lindon and Malek (NeurIPS 2022), *Anytime-Valid Inference for Multinomial Count
   Data*, https://arxiv.org/abs/2011.03567. The Dirichlet-mixture evidence
   construction is established, not claimed here as a new method.
4. Hemerik and Goeman (2018), *Exact testing with random permutations*,
   https://doi.org/10.1007/s11749-017-0571-1. Exact conditional Monte Carlo
   validity and the plus-one treatment are credited.
5. Koning (2026 revision v5), *Measuring Evidence against Exchangeability and
   Group Invariance with E-values*, https://arxiv.org/abs/2310.01153v5.
   General group-invariance evidence and filtrations are existing theory.
6. For the alternative `spin.3` route: Casanellas–Homs–Torres (2024),
   https://doi.org/10.1137/23M1605302; *Computing phylogenetic invariants for
   time-reversible models: from TN93 to its submodels* (2026),
   https://arxiv.org/abs/2505.20526. These materially advance invariant
   calculations, so we did not present the entire ATR extension as untouched
   mathematical territory. A separate agent owns `spin.3`.

## Searches and what they did not establish

Searches included SPIn with “sampling”, “MCMC”, “large taxa”, “21”, “sparse”,
“conditional”, “group invariants”; stationary-base/ATR linear spans; and general
multinomial/group-invariance evidence. We found no later named SPIn sampling
implementation settling the exact large-taxon question. This is bounded search
evidence, not a proof of historical originality. General statistical tools already
answer important ingredients, and the PR must credit that fact.

## Established here

- A concrete sparse implementation for the four existing SPIn symmetry groups,
  independent of a fixed taxon bound.
- An explicit finite observation-law formulation and source proof of the mean
  and first-crossing guarantee, factorial updates and full closed form.
- Exact singleton-orbit blindness for this evidence statistic.
- An all-taxon positive interaction construction: every proper population
  marginal is uniform, yet exact distance to each symmetry class is `eta/2`.
- Finite rank core for the credited iid Monte Carlo option, plus exact integer
  ranking in its executable implementation.

The group-theoretic model bridge and general statistical ideas are not new.
The claimed contribution is a targeted algorithm/application with an explicit
obstruction and reviewed formal draft, not a complete solution of `spin.2`.

## Routes considered and parked

An orientation-biased mixture over `M` complement orbits can be averaged over
hidden signs. Its sample law agrees with the symmetric law before repeated
orbits, suggesting a collision-based minimax lower bound. We did not include
that stronger statistical impossibility theorem in the paper: a complete
finite-mixture formal bridge and sharp dependence on effect size remain to be
reviewed. The proved singleton statement is only about the supplied procedure.

The full likelihood-ratio conditional test has no evidence from singleton
orbits of fixed sizes either, but this is described as a property of its fixed
conditional statistic rather than a universal impossibility theorem.

## Remaining open work

Power/sample guarantees under phylogenetic restrictions; correlated sites
outside the stated conditional symmetry law; missing-data mechanisms; a
consistent class-selection policy; empirical comparison with SPIn; mathematical
and novelty review by an independent specialist; Lean compilation and Palomar
validation. Status remains **Partial**.
