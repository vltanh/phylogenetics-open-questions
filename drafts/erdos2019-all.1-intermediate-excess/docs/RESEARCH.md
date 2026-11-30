# Prior-work audit — November 30, 2026

## Exact source question

Erdős, van Iersel and Jones, *Not all phylogenetic networks are leaf-reconstructible* (J. Math. Biol. 79, 1623–1638, 2019, DOI 10.1007/s00285-019-01405-9), Section 5 explicitly asks whether leaf-reconstructibility might hold for the then-unexplored strict excess interval

`3 < |E|-|V| < 2^(r-1)*(r-1)-2r`.

The same paragraph separately asks for counterexamples of **linear** edge excess. These are indexed as distinct catalogue questions `erdos2019-all.1` and `erdos2019-all.2`.

## New implication and dependency

The compiled and axiom-audited construction from [upstream PR #466](https://github.com/vltanh/phylogenetics-open-questions/pull/466) gives a family of nonisomorphic simple binary networks with identical leaf-deletion decks and edge excess `4r-10`, all `r>=4`. The present paper adds only the missing strict arithmetic inclusion for every r. It thus inherits *all* the limitations and possible proof/priority issues of #466. It would be misleading to claim an independent new network construction or to treat this row as solved regardless of upstream validation.

## Repository and literature search

GitHub all-state PR/issue searches for the exact `.1` ID, the interval phrase and intermediate excess returned no existing attempted PR. Search did find the already active upstream `.2` project (#466), and this corollary is explicitly stacked onto it. Original primary article was checked both at [Springer](https://doi.org/10.1007/s00285-019-01405-9) and [PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800874/), including the exact two problems and the original convention that leaf suppression retains multiplicities. Follow-up searches for intermediate-excess and phylogenetic leaf reconstructibility did not reveal a published earlier interval counterexample, but no exhaustive priority guarantee is made.

The parity gadget is classical Cai–Fürer–Immerman (Combinatorica 1992, DOI 10.1007/BF01305232), and is credited in #466. This new PR credits the entirety of #466's construction and proof, rather than claiming those ingredients as new.

## Status

**Claimed mathematical closure, dependent on #466.** The three target statements are exact natural-number and actual-graph consequences of the upstream construction. The Lean build and axiom audit passed. Comparator, NanoDa, external Palomar submission, and independent peer review remain pending.
