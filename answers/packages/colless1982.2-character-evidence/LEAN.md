# Lean draft

The toolchain is Lean v4.37.0-rc1 with Mathlib pinned to commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Compilation and Comparator execution were deferred.

The quartet distribution is a sum over the two internal states. Fixing a quartet and permuting its tips realizes the two matching classes. The finite block model uses a distribution over profiles padded with zeros and uses a uniform relabeling of positions for each profile. This encodes the only partition quantities needed here, the number of blocks and fraction of same-block pairs. The proof in the paper establishes the correlation and all-matching likelihood from the generative model. The sharp interval targets the finite likelihood and calibrated-correlation feasible set. Its algorithmic cost is justified by candidate enumeration in the paper and implemented in the Python source.

| Statement | Unfinished proof |
| --- | --- |
| quartet_formula | Exact four-leaf probabilities and their ratio |
| homogeneous_monotone | Strict increase of the homogeneous ratio |
| copy_correlation | Correlation of two observed-pattern indicators |
| copy_range | Sharp unrestricted dependence interval |
| block_profile_bounds | Attained balanced and concentrated bounds for each block count |
| sharp_interval | Endpoint mixtures, support reduction and the full attained interval |
| six_character_decisions | Two feasible opposing witnesses and the exact upper endpoint at correlation one-half |

The archive includes the manuscript, checks, definitions and Palomar Challenge and Solution wrappers. The Solution links to the current proof scaffolds.
