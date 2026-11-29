# Combinatorics research selection: second batch

This batch continues the work in [PR #29](https://github.com/vltanh/phylogenetics-open-questions/pull/29) on different catalogue questions. The catalogue and reference package now live at the repository root; the older `random-notes/` prefix is not present in this checkout.

## Selection and scope

Older questions were considered first, then ranked by a concrete route to an algorithm, a complexity result, or a theorem that applies to a broad class. Three independent agents developed the selected questions in parallel. Existing open pull requests were also checked for overlapping question IDs before selection.

| Priority | Question | Proposed contribution | Boundary |
| --- | --- | --- | --- |
| 1 | [Gusfield (2002), question 3](gusfield2002.3-frequency-filtered-uniqueness/) | A site-count-independent uniqueness guarantee for frequency-filtered compatible haplotypes, with an exact random-pairing bound and a deterministic certificate. | Applies uniformly conditional on a compatible haplotype matrix whose two alleles at every site meet the frequency threshold. Does not assert the original conjecture for arbitrary unfiltered coalescent sampling. |
| 2 | [Gambette, Berry and Paul (2009), question 1](gambette2009.1-generator-growth/) | Factorial-scale lower and upper bounds on the actual unlabelled generator count. | Determines the coefficient of the leading logarithmic term; does not determine the exponential factor or an exact counting formula. |
| 3 | [Fischer et al. (2023), question 20](fischer2023-balance.20-b2-finite-variance/) | Exact finite-size formulas for both Yule and uniform/PDA variances of the binary-tree B2 index, including a recurrence using a constant number of rational registers. | The earlier weighted finite Yule sum is credited. The new Yule result is its simpler closed form and direct leaf-growth derivation; storage in bits grows with the output. |

Each selected question has its own manuscript, Lean proof draft, independent computational checks, manual review record, and Palomar submission files. A source review and checks on finite examples are distinct from Lean kernel verification. No Lean compilation, comparator execution, or Palomar submission was performed for this batch.

## Results and checks

- **Haplotyping:** for any compatible matrix on `2n` distinguishable chromosome copies with both allele counts at every site at least `s > 0`, the nonuniqueness probability under uniform pairing is at most `floor(2n/s) * 2^s * binom(n,s) / binom(2n,s)`. An explicit exponential envelope and a deterministic private-mutation ambiguity result are included. The finite checker covered 4,017 compatible matrices, 17,881 matrix–matching instances, 49 exact probability identities, and 230 mutation relocations.
- **Generator enumeration:** for the original unlabelled directed-multigraph model, `k! <= 8*g_k` for `k >= 2` and `g_k <= (256*k)^k` for `k >= 1`. The paper deduces `log(g_k) = k log(k) + O(k)` using Stirling; that asymptotic deduction is outside the finite Lean targets. Generic matrix-isomorphism checks cover all 872 permutations for `2 <= k <= 6`, and separate exhaustive enumeration recovers `g_1=1` and `g_2=4`.
- **B2 variance:** the Yule closed form is `2 - 2*binom(2n-2,n-1)/4^(n-1) - H_(n-1)^(2)`. The PDA formula is a nonrecursive finite Catalan sum and yields a first-order variance recurrence. Exact checks cover both moment recurrences through 120 leaves, all 6,918 plane trees through ten leaves, and direct Yule growth through nine leaves.

There are **38 Palomar targets** across the three packages: 12 for haplotyping, 12 for generators, and 14 for B2. Independent Challenges copy theorem-free definitions and import only Mathlib; Solutions import the corresponding proof libraries. The packages include source-to-paper-to-Lean scope descriptions and explicitly distinguish proposed new contributions from prior results. See each directory's `REVIEW.md` for the checks actually performed.

## A stalled route: Leclerc (1995), question 5

The least-squares problem with a prescribed weighted minimum spanning tree was examined first because it is older and a hardness result would settle an important algorithmic issue. The following elementary reduction was established on paper, but its complexity-theoretic dependency was not sufficiently audited to justify a fourth submission package. The catalogue question therefore remains open in this batch.

### Established structural reduction

Let the prescribed MST be a star with centre `o`, leaf set `X`, and all star-edge lengths equal to a positive real `R`. Write `u(x,y)` for the distances between leaves of a proposed tree metric. The entire feasible fibre is exactly

\[
u\text{ ultrametric},\qquad R\leq u(x,y)\leq 2R\quad(x\ne y).
\]

Indeed, the four-point condition applied to `o,x,y,z` is precisely the ultrametric condition on `u`. Its repeated-index cases give the upper bound `2R`. The MST cycle criterion gives the lower bound `R`. Conversely, these conditions make the augmented distance matrix a tree metric and retain the star as an MST. Strict lower bounds give uniqueness of that MST.

For unit-interval dissimilarity data `D`, choose any fixed rational `0 < epsilon <= 1/2`, put `R=1`, and transform each off-diagonal datum to

\[
D'(x,y)=1+\varepsilon+\varepsilon D(x,y),\qquad D'(o,x)=1.
\]

These are metric input data with a unique equal-weight star MST and aspect ratio at most `1+2 epsilon`. Unit-interval ultrametrics transform in the same way. Any feasible star-fibre solution can first be clipped on leaf pairs to `[1+epsilon,1+2 epsilon]`. A monotone scalar clipping preserves ultrametricity and cannot increase squared error against data in that interval. Applying the inverse affine map then recovers a unit-interval ultrametric. The objective scales by exactly `epsilon^2` in both directions. Thus an exact optimization or multiplicative approximation algorithm for the constrained star instance would give the corresponding algorithm for continuous least-squares ultrametric fitting.

### What remains to audit

The reduction above does not itself prove NP-hardness. A matching primary-source hardness theorem for *unrestricted real or rational fitted ultrametric values* must be checked, or a new hardness reduction supplied. It is not legitimate to transfer a theorem about a prescribed discrete weight grid without an additional argument.

The full text of [Day (1987), pp. 462–464](https://doi.org/10.1007/BF02458863) explicitly restricts additive-tree edge weights to positive half-integers. Its binary-data truncation argument cannot simply be reused to constrain arbitrary real fitted values to two levels. This is a limitation of that citation for this reduction, not a claim that the continuous problem is tractable or that no suitable hardness result exists. Later work, including [Fahey et al. (2008)](https://arxiv.org/abs/0808.3979), does state hardness for least-squares equidistant-tree fitting; the exact original reduction and conventions still need checking. The [Leclerc–Makarenkov follow-up](https://www.labunix.uqam.ca/~makarenkov_v/makarenv/2-trees.pdf) supplies the tree-metric and MST conventions used above.

The incomplete Lean source for this route is excluded from the submission directories. This record preserves the established reduction and the precise missing dependency so that later work can resume without treating it as a proved hardness result.

## Further triage

The tree-balance search also checked later literature before pursuing variance formulas. A candidate involving Coronado (2020), question 3, was set aside after finding an existing exact recurrence. Work on finite even-tree inducibility was not promoted to a result because a complete general proof was not obtained. The selected B2 package records its more detailed literature search and the distinction between earlier expectation/limit results and the finite formulas proved here.
