# Final selection screen

The coordinating agent's final target-specific search across open, closed and merged pull requests returned **zero matches for `moulton2017.3`**. The screen also covered the main tree and PR inventory.

The parallel candidate `asano2012.2` was **discarded from publication** after prior work in [PR #10](https://github.com/vltanh/phylogenetics-open-questions/pull/10) was found. It is not included in this question's deliverable.

The source scope and mathematical contribution are in [the verification record](STATUS.md).

## Prior work and selection

- Repository main and the available PR inventory were screened; no prior directory or PR for `moulton2017.3` was found.
- A final target-specific search across all PR states returned zero matches for `moulton2017.3`. The parallel `asano2012.2` candidate was discarded after prior work in PR #10 was found; see `RESEARCH.md`.
- The 2017 authors explicitly cite Steel–Penny's 1993 distributions-of-tree-metrics paper. Its published abstract was checked and it is credited as tree-metric background; this draft claims neither the second-moment method nor permutation counting as new.
- Primary-source searches for network RF permutation/relabelled moments and variances did not locate the same multiplicity-level pair-histogram formula. This is a bounded search, not an exhaustive novelty guarantee.
- The full-multiset convention was checked directly. Treating repeated clusters as a set, or multiplying their multiplicities when counting matches, gives the wrong answer.

### Earlier candidates parked in this pass

`choy2004.2` asks for an approximation algorithm for unrestricted maximum agreement subnetworks (MASN); `choy2004.3` asks to improve the quadratic level-1 algorithm. The original 2004 paper and the [2008 author-hosted nested-network extension](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected090224.pdf) were inspected. The latter establishes NP-hardness for two networks, even with one tree. Its forcing gadgets use large padding subtrees, so the reduction does not directly yield a useful approximation gap. Enumerating displayed trees gives an elementary exponential-in-reticulation baseline, not a substantive new improvement. No new MASN claim is made. These routes were parked to prioritize a complete, verifiable conditional moment result.
