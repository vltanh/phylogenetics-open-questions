# Parked directions and remaining work

## Excluded duplicate route

`stelar.3` asks about nonbinary input trees. The current STELAR-X author implementation already has explicit retained-polytomy inference and exact final scoring. A resolved-triplet extension would duplicate it, so the work switched to the untouched joint-rooting question `stelar.2`.

## Larger-tree extension: mathematical route, not a submitted theorem

Replacing a macro leaf `a` by a shared rooted clade `A` of size `a` gives multiplicities `a,a,a,1` for the four macrotriplets. The source drafts `weighted_balanced`, `weighted_pendant`, and `weighted_gap` prove the corresponding literal weighted-quartet score formulas. On discordant macroquartets, the pendant-root advantage is `2a`.

A larger-tree argument must prove, on actual trees, that when the gene clade `A` equals its species counterpart, moving a gene root from inside `A` to its stem cannot decrease agreement with a candidate retaining `A` as a clade. Triples with at most one leaf in `A` retain their stem-rooted restriction; triples with at least two leaves in `A` are already matched at the stem. A good event that coalesces each internal pair inside `A` can then reduce to the weighted quartet law. The finite exceptional-event algebra is recorded in `Amplification.lean`.

The arbitrary-clade substitution and every-edge-root correspondence have not been fully formalized. No arbitrary-taxon-count theorem from this route is included in the paper or Palomar targets. The concrete five-taxon literal-kernel theorem was completed instead and already supplies an identifiable positive-length inconsistency family.

## Remaining original scope

- General exact or approximation algorithms for joint root optimization with an explicitly specified candidate family.
- A modified objective that preserves statistical consistency while estimating species roots from unrooted gene trees.
- Generalization of the explicit failure family to every taxon count with a complete literal-tree proof.
- Wrong **unrooted** species-tree topology under this objective. The completed result only changes the root.
- Kernel compilation and proof replay, specialist mathematical review, and external Palomar submission.

The package does not mark the catalogue question solved.
