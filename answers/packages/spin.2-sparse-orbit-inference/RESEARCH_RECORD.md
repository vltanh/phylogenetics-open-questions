# Research and novelty record — spin.2

## Selection and repository audit

Initial audit: 2026-11-29; selector continuation audited 2026-11-30. Base main commit:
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
   criterion are existing work. **Its Discussion explicitly says the implementation
   uses invariants containing observed patterns. Observed-pattern sparsity is
   therefore prior work, a fact corrected explicitly during this continuation.**
   Publisher PDF and indexed full-text extracts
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
7. Lugosi and Mendelson (2019), *Mean estimation and regression under heavy-tailed
   distributions—a survey*, https://arxiv.org/abs/1906.04280. The general
   median-of-means amplification technique and uniform mean-estimation ideas are
   established statistics. We do not claim either as new. The selector specializes
   a simple squared-error/median construction to the complete SPIn symmetry
   hierarchy, with finite constants, exact executable decisions and a matching
   finite-law proof draft.

## Searches and what they did not establish

Searches included SPIn with “sampling”, “MCMC”, “large taxa”, “21”, “sparse”,
“conditional”, “group invariants”; stationary-base/ATR linear spans; and general
multinomial/group-invariance evidence. We found no later named SPIn sampling
implementation settling the exact large-taxon question. This is bounded search
evidence, not a proof of historical originality. General statistical tools already
answer important ingredients, and the PR must credit that fact.

The continuation repeated primary searches for SPIn plus sampling, larger taxa,
later implementations and median-of-means phylogenetic invariants. The original
paper's observed-pattern restriction was confirmed in its Discussion. No later
source found in this bounded search supplied this exact calibrated smallest-class
selector; broad uniform median methods already cover the statistical mechanism.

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
- A first-accepted symmetry selector over the full JC–K80–K81–SSM–GMM hierarchy.
  The actual iid product law gives `E||p_hat-p||²=(1-sum(p²))/m`. A single block
  event controls all pattern-pair errors with failure at most `1/16` when
  `m*epsilon²>=32`. With `B=2r+1` blocks, failure is at most
  `choose(B,r+1)/16^(r+1) <= 4^(-r)/16`.
- An exact integer acceptance rule `D²<=32m` for every within-orbit median count
  difference, with finite full-correctness guarantee when every smaller class
  has a gap satisfying `m*Delta²>128`.
- Universal finite-alphabet consistency, proved by explicit finite cutoffs for
  block size and block count. This completes the fixed-finite-iid linear-hierarchy
  selection scope and is stronger than the earlier package's rejection-only claim.

The group-theoretic model bridge and general statistical ideas are not new.
The claimed contribution is a calibrated all-taxon algorithm/application with
finite power and consistency, an explicit obstruction, and reviewed formal drafts.
Status is **Claimed theoretical resolution of `spin.2`**. The literal catalogue
request is to extend SPIn beyond its species limit through statistical work,
in particular sampling-based inference. The arbitrary-taxon implementation,
finite iid calibration and consistent smallest-symmetry selector supply that
extension in the original linear-model setting. The catalogue does not request
convex stochastic-mixture membership or preservation of the original AICc ranking;
neither is asserted here. The statistical ingredients and original SPIn sparsity
remain explicitly credited prior work.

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

## Further work and validation

Sharper power/sample guarantees under phylogenetic restrictions; correlated sites
outside the stated conditional symmetry law; missing-data mechanisms; a
stochastic mixture-membership criterion; empirical comparison with SPIn; mathematical
and novelty review by an independent specialist; external Palomar validation. These remain limitations and further research directions; the claimed
catalogue resolution is the theoretical sampling-based extension stated above.


## Integration review, 1 December 2026

The original published SPIn PDF was read directly at Discussion p.936. It already states that implementation uses observed-pattern invariants and explicitly asks for sampling-based statistical work beyond its 21-species limit. The claimed addition is the calibrated finite-iid linear-symmetry selector and its power/consistency statements, rather than observed-pattern sparsity or a new general e-value/median principle. A refreshed primary-source screen did not identify a complete published instance of that extension. Stochastic mixture membership and practical performance remain outside the claimed theorem.

The pinned full build, all 31 original target axiom audits and both Lean and NanoDa Comparator kernels pass. The complete audit in `lean/scripts/FullAudit.lean` covers 512 library and independent Solution declarations, finding only `propext`, `Quot.sound` and `Classical.choice`.

All 66 original theorem headers are preserved, with only the intended `n` made explicit in `totalVariation_to_uniform`. `Defs.lean`, `SelectorDefs.lean` and the comparator configuration are byte-identical to the original PR. Proof repairs make finite-product and count-sum rewrites explicit, supply finite-function/test arguments and finite-set witnesses, and use nonnegative multiplication directly in strict-inequality arguments. The independent Solution replays the same complete proofs against its literal copied definitions. Challenge retains the same module/section scopes and 35 supporting proofs, replacing only the 31 configured target proofs with intentional holes. No equality between recursive model copies or desired probability conclusion is assumed.
