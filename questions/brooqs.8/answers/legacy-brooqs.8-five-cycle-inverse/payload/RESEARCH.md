# Selection, prior-work audit, and continuation checkpoint

Date: November 29, 2026 (user-local date). Repository main baseline:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection and exclusions

The initial effort prioritized older QNet2007, Durand2011 and SNaQ2016 questions. Their retained results
are in separate PRs #299, #302 and #308. Continuing the most promising directions yielded exact
finite-locus selection statistics and continuous local cycle optimization. The QNet sequence-to-weight
bridge remained too large; routine projection bounds were not packaged as a new solution.

An updated screen covered all 63 theoretical entries in the Quartet and quintet inference family.
Questions already attempted elsewhere were excluded, including parked attempts under another ID.
For example, banos2019.2 was attempted and parked inside nanuq-plus.3 and yang2014-quartetbased.3
research notes. NANUQ's broader consistency route has published NANUQ+ results. The internal-triangle
stochastic-image route overlaps PR#20's allman2024.1 work. These exclusions motivated moving to a
newer, clean numerical-compression question instead of repeating older work.

## BROOQS repository audit

All 402 remote refs were inspected. `git grep` searched Markdown, TeX, Lean and Python for
`BROOQS|brooqs\.8|cycle parameters.*F.matrix|F.matrix.*inheritance`, excluding the catalogue itself.
There were zero matching source/note files and zero scan errors. `git log --all --grep=brooqs -i`
returned no commits. Directory/prefix scans and all-state PR searches found no previous original
attempt. Search queries included `repo:vltanh/phylogenetics-open-questions brooqs`, `brooqs.8`, and
parameter-recovery variants. This audit is a dated coverage statement, not a proof that every
unindexed discussion is absent.

The reference layout `fischer2025-perfect.3-fixing-taxon-extremum` supplies the paper/checks/Lean/
Palomar structure. No prior question directory is modified by this PR.

## Primary literature and code

1. Arasti–Mirarab, BROOQS, DOI 10.64898/2026.08.31.748319. Definition 3 specifies the F sum; Discussion
   explicitly requests inheritance and branch-length recovery from F. Current PubMed abstract
   (October 26 version 2, https://pubmed.ncbi.nlm.nih.gov/42818219/) calls spectral consistency a conjecture.
   The PMC/cached earlier text (https://pmc.ncbi.nlm.nih.gov/articles/PMC13622453/) still includes a
   stronger circular-Robinson spectral corollary; it is not used as a valid resolution of brooqs.1.
2. Allman–Baños–Garrote-Lopez–Rhodes2024, DOI 10.1007/s11538-024-01339-4. Propositions 22/24 already
   recover the numerical parameters from full quartet CFs. Proposition 24 also explains invisibility
   of hybrid incoming lengths with one sampled descendant. Our contribution is recovery after F
   compression and its complete five-component stochastic image, not rediscovery of full-CF identifiability.
3. Baños2019, DOI 10.1007/s11538-018-0485-4: prior topological quartet identifiability and local models.
4. Official code https://github.com/shayesteh99/BROOQS. Inspected README blob
   `32425672831bd05b52183dc207769b3e4fe5b3d2`, circular_seriation.py blob
   `ced88df29942d5ba4e13537441cd7a7f9a93ec78`, and count_quartets.py blob
   `4100ba4a6fd8356fe421049309ed67a8c21d7121`. The implementation agrees with the summed CF definition.

Web queries included `BROOQS infer cycle parameters F matrix gamma branch lengths 2026`,
`BROOQS five cycle F matrix identifiability parameters inverse`, `"BROOQS" "parameters" "F-matrix"`,
and full-CF identifiability searches. Both search engines were used; primary article text and official
code were inspected. No matching compressed inverse was found. Novelty remains a review question.

## Parked spectral route (brooqs.1)

Before selecting brooqs.8, a bounded exploratory search used the actual two-parent single-cycle CF map
for each d=4,...,19, with 2,000 parameter draws per size (32,000 total). Uniform and boundary-enriched
beta draws, clipped to the strict stochastic domain, produced no reliable spectral-order counterexample.
This is experimental evidence only, not a proof of the conjecture. A broader arbitrary circular-split
matrix class does have PCA order failures, so extending a generic spectral argument to that larger
class is not justified. No brooqs.1 solution or separate PR is claimed. Its missing bridge is a valid
spectral order theorem for the actual NMSC F family.

## Retained derivation and review

The explicit five quartet rows imply four positive contrasts and one zero. The two sums S,T factor
through middle survival y and w=gx+(1-g)z. A quadratic gives y; complementary contrast-pair masses
recover inheritance, followed by two rational edge inverses. Strict positivity supplies the complete
stochastic test. All eleven wrong circular orders have a symbolic negative contrast, so topology
recovery is finite and independent of the spectral conjecture.

Independent review re-derived the CF aggregation and every order certificate, verified the root and
image proof, and found a general-chart sign typo in the E coefficient of F24. That typo was corrected
before release; the E=0 forward model was unaffected. Rational and radical implementation checks are
independent of the Lean proof scripts. No Lean compilation or external submission was performed.

## Remaining boundary

The package closes the positive five-component population inverse. It does not yet invert larger
compressed matrices, fit noisy matrices, quantify sampling uncertainty, or infer hybrid-edge lengths
that distinct-component quartets do not observe. The five-component result applies to arbitrary
attached taxon blocks, not just networks with five leaves. A future larger-cycle inverse must account
for all extra terms in F rather than incorrectly treating a principal five-row submatrix as a new F.

BROOQS already establishes order and hybrid-component recovery from F in its stated regime.
The finite order/zero certificates here are credited specializations supporting the numerical inverse,
not a claim of new general topological identifiability.

## November 30 universal-cycle derivation and remaining barrier

A new universal quartet-cancellation lemma establishes an all-size formula for interior cyclic F differences. For d≥8 the compressed middle edges are invertible by consecutive difference ratios, and for d=7 one scalar quadratic has a unique stochastic root. In every d≥7 an ordinary F[0,1] entry then determines inheritance because its coefficient is a sum of nonnegative contributions with at least one strictly positive quartet. This avoids the invalid shortcut of treating a principal five-row submatrix of a larger F as a five-cycle F.

The dated repository/PR and literature audits above are retained. Earlier full quartet-CF identifiability is prior art (Allman et al. 2024); BROOQS's topological work and spectral-order conjecture are likewise credited. This package's claimed original contribution is explicit parameter reconstruction from the compressed F statistic in the positive model.

New numerical verification uses independent direct quartet enumeration, 729 d7 exhaustive rational cases, further exact parameter points through d20, and 84,080 independent quartet cancellation groups from both parental tree orders. The universal proof is a mathematical case-partition argument, **not** a finite-size generalization by extrapolation from examples. The universal counting lemma, NMSC graph reduction, and gene-tree Hoeffding corollary are not yet Lean kernel formalized. The broad unknown-order, noisy, structural-unidentifiability questions stay Partial.
