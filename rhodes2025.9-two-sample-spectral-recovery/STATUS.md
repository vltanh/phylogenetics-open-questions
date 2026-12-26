# Status and continuation checkpoint

**Catalogue question `rhodes2025.9`: Partial.**

**Separated constant-rate reconstruction and fixed linked-block theorem: Claimed.** This status means
a complete mathematical argument and source-reviewed Lean drafts are supplied;
it does not mean compiled, kernel-verified or peer-reviewed.

The original question concerns sequence data from multiple samples of the
hybrid taxon. The first draft used exact coalescence-time laws, so its sequence
observation interface required an explicit extension.

The current continuation establishes the following route under a known-rate
Jukes–Cantor clock, conditional site independence and no recombination within
each locus. For two sampled copies, the product of the centered match scores
over k linked sites has expectation E[exp(−(8μ/3)kT)]. Thus linked-block laws
supply Laplace samples of the pair's coalescence time. This observation and
compact-interval moment uniqueness are standard background.

A bounded-complexity extension is now included: comparing two profiles
with at most B population edges each (including the root stem), multiply their
Laplace-sample difference by one positive linear denominator per edge. The
result is a sum of at most 4B geometric sequences multiplied by polynomials
of degree below 2B. A monic forward recurrence of order at most 8B² then shows
that a block length 8B²−1 suffices at the level of exact population sequence
distributions. The recurrence is derived from the actual endpoint terms.

Three new Lean modules supply complete source proofs for the actual JC
observation identity, endpoint normalization and clearing, affine-geometric
annihilation and finite-to-all sample extension. Independent collaborating
agents reviewed the full mathematical implication and all three modules.
The continuous integration and classical Hausdorff probability-measure
interfaces remain explicit handwritten background, not Lean theorem claims.

One unknown global positive mutation rate is also covered up to the unavoidable
common scale: topology and inheritance parameters are identified, while ages
and coalescent rates are recovered in mutation-time units. An exact source
theorem verifies the edge-sample rescaling identity. The paper also gives the
standard O(mL) prefix-moment estimator and its union-Hoeffding bound, without
claiming a conditioned network-reconstruction guarantee.

This is fixed finite block length with an exact law across loci, not a claim
of reconstruction from a finite realized alignment or a uniform number of
loci. The unrestricted question still includes equal or time-varying rates,
simultaneous events, unknown mutation variation and practical inference.
