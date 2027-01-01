# Formalization of the CASTER quartet comparisons

The Lean project uses the finite alphabet and full species-tree sampling definitions in [Defs](../lean/CasterGTR/Defs.lean). It distinguishes the observed letters from the random objects used to define their law. The [proof guide](../CLAIM_MAP.md) identifies the comparison targets.

## The experiment

A species tree is a hierarchy on a finite taxon set with strictly increasing ages on proper inclusions. The coalescent uses independent standard exponential clocks scaled by the number of available pairs and independent choices of a merging pair. Time is measured in coalescent units. The interpretation of this time scale in terms of population sizes is biological input.

For each genealogy the substitution length integrates a positive, locally integrable population rate along the gene edge. The finite-state chain has a reversible generator and a stationary law positive on all states. Conditional on that draw, the pattern probabilities at the tips sum over internal states. The definitions `geneLaw` and `pairLaw` first draw the genealogy independently of the substitution parameters. In `pairMass` the two probabilities are multiplied for the same draw. The product across loci uses independent copies of the whole experiment.

[TreeBridge](../lean/CasterGTR/TreeBridge.lean) relates the statement definitions to the [CASTER library](https://github.com/formal-phylogenetics/lean4-caster/tree/6911189d039b746e16dbf28a315fe186d71cf9ef). The proofs use its restrictions of the population process to sampled leaves and use the [wASTRAL library](https://github.com/formal-phylogenetics/lean4-wastral/tree/f3f51d358c25d9c38dd13174068099213f166707) for quartet histories. The [manifest](../lean/lake-manifest.json) pins these imports and their transitive dependencies.

## Recovery from pairs

On an ordered quartet, `pair_means` gives the trace formula for all three pairings. The dependence on the pendant lengths is only through their sum. The proof transfers the strict excess to the induced species quartet, proves integrability by averaging the nonnegative score conditionally, and applies the strong law and quartet determination. The general transfer argument in Section 2 is implemented for the relevant scores. There is no hypothesis that a supplied population expectation is largest at the truth.

The fitted common frequencies are the empirical frequencies from the first column at a fixed leaf in the sample being scored. The positive results assert almost sure eventual unique maximization over binary unrooted trees. They address the statistical objective. An implementation of a tree search, finite-sample accuracy, and linkage or recombination between the sampled columns are outside this claim.

## Single columns

The compact sampler in `locus` has middle age $τ$, outgroup separation $T$ and first interval $h=τ/(n+2)$. The joint distribution of distances is compared to that of the full population construction for any $0<h<τ$. For the displayed sequence of widths, `caterpillar_law` identifies the species split and the observed column law by recovering the unrooted pattern probabilities from those distances. The outgroup and the first pair are explicit. An arbitrary labeling of a fixed caterpillar is a permutation of the leaf positions.

In `atSpeed` take $τ=n+2$, $T=1$ and a common multiplier $g$. Thus $h=1$. The definition `speedLaw` mixes the resulting observed column laws by finite summation. The weights in `EqualLaws` are strictly positive and sum to one, with weighted mean speed one. A list of speed atoms may have repeated entries. Adding the probabilities at each common value gives the support convention in the paper. All sufficiently large finite $n$ work. Equality holds both for one observation and for the infinite product laws. The integer generator and its non-lumpability are checked in Lean. The success identity is for arbitrary measurable split rules on a sequence of columns. Finite prefixes are special cases. Conditioning on an independent seed gives the randomized version in the paper.

For Theorem A the contrast of two scores can be any real function on the quartet patterns. The simple spectrum obstruction chooses the rate profile before the contrast. Its formal statement uses a designated pair of resolutions. Relabeling gives the other pairs since the separation and regularity tests include every assignment and outgroup. In the communicating-class result the contrast is fixed before the choice of rate profile. The boundary computation isolates distinct exponentials by elimination and excludes finitely many singular choices of the common ancestral rate. Lean proves eventual strict loss in the informative case and an asymptotic upper bound of one half for strict success in the zero-mean case.

For Theorem B independence is imposed on the population sigma algebras. It enters the proof of the order of the limiting scores. Empirical convergence of the pair matrices uses independence of loci. Theorem C uses this convergence under a common binary multiplier and proves the wrong unique maximizer for all reference taxa at once. With the speed distribution, ancestral rate and generator supplied, [KnownSpeed](../lean/CasterGTR/KnownSpeed.lean) identifies the species distances and proves the strict four-point comparison. This is a population identification argument.

## Checks

The [paper dependencies](paper_routes.tsv) and [route comparison](route_differences.tsv) record where the mathematical exposition and the proofs use different intermediate results. [Reproduction](../README.md) covers the exact signatures, finite tests, clean build, axiom audit, Comparator, Lean, Nanoda, verified Con-Ron and module replay. Only the Challenge has unproved statement templates. The library and Solution use only `propext`, `Quot.sound` and `Classical.choice`. The finite tests are independent of the proofs.
