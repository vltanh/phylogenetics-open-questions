# One-boundary realignment during an NNI in BAli-Phy

[redelings2005.6](../../../questions/redelings2005.6.json) concerns a four-boundary neighborhood of an internal branch. The 2005 sampler's five-way update proposes the current topology and its two nearest-neighbor interchanges, then resamples alignments on all five local edges with the full ordered four-boundary alignment fixed. The appendix proposes retaining the ordered projection onto only three boundary rows and allowing the fourth row to realign in the same update. A neighborhood boundary row can be an observed tip or the attachment node of a remaining subtree. [Redelings and Suchard (2005), pp. 407, 418](https://www.bali-phy.org/Redelings_and_Suchard_2005.pdf#page=18).

## Published source

BAli-Phy [release 4.3](https://github.com/bredelings/BAli-Phy/releases/tag/4.3), commit `80b0402eed0157f31ecb57e0efc34c03ed83050c`, contains this five-edge update.

1. `three_way_topology_and_A5_2D_sample` constructs the current resolution and both NNIs. Every candidate uses the same selected actual node in local boundary slot 0. The other three boundary labels are remapped to the order used by that candidate. [Topology candidates](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/mcmc/sample-topology-NNI.cc#L686-L727), [boundary ordering](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/dp/5way.cc#L67-L101).
2. The two-dimensional dynamic program consumes the free boundary row and the ordered column mask of the other three. For the fixed projection, it removes columns that contain none of those three and restricts their consuming transitions to the corresponding mask. It combines cached subtree likelihoods using the candidate local topology. The traceback restores the concrete path, multiplies the generalized-path probability by the expansion probability, and installs all five proposed edge alignments. [Profile and DP](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/mcmc/sample-A5-2D.cc#L54-L174), [traceback and edge update](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/mcmc/sample-A5-2D.cc#L176-L207).
3. The multi-candidate code divides the weighted posterior scores by their actual proposal-path probabilities and uses `choose_MH`. It includes the lengths of the two internal sequences in candidate weighting and the final length correction. The topology scheduler exposes the move via `NNI+A_fraction` and `A5_fraction`. The latter defaults to zero, so selecting the combined update alone normally invokes the narrower three-edge dynamic program. The earlier 3.6.1 release already had that narrower NNI plus boundary-realignment move. [Candidate selection and correction](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/mcmc/sample-A5-2D.cc#L348-L531), [move scheduler](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/mcmc/moves.cc#L611-L630), [A5 setting](https://github.com/bredelings/BAli-Phy/blob/80b0402eed0157f31ecb57e0efc34c03ed83050c/src/mcmc/sample-topology-NNI.cc#L816-L823), [3.6.1 source](https://github.com/bredelings/BAli-Phy/blob/898b7c99a1d29eccf2756b407bd5ff714d2886f1/src/mcmc/sample-topology-NNI.cc#L599-L639).

The released Linux 4.3 binary ran the following synthetic quartet through 30 iterations. It logged 30 entries to `three_way_topology_and_A5_2D_sample` and wrote sampled trees and alignments. Omitting only the A5 setting gave 30 three-edge callbacks and zero five-edge callbacks in a separate run with the same seed. This checks that the literal five-edge update can be reached. It does not isolate the move's acceptance rate or mixing effect.

```sh
cat > quartet.fasta <<'FASTA'
>a
ACGTACGTTGCA
>b
ACGCACGTTGA
>c
ACGTTCGTAGCA
>d
ACGTCGTTGCA
FASTA
bali-phy --seed=6013 --verbose=3 --set 'NNI+A_fraction=1' \
    --set A5_fraction=1 quartet.fasta --iterations=30 --name=quartet-a5 --alphabet=DNA
```

## Remaining question

The 2007 authors' comparison reported 2112 versus 66 median iterations under its convergence diagnostic on one 27-sequence dataset when adding an alignment-aware subtree-prune-and-regraft (SPR) kernel. The experimental intervention was the addition of SPR. A comparison isolating the effect of the one-free-boundary five-edge NNI remains open in this record. [Redelings and Suchard (2007), “Improved MCMC mixing,” Figure 7](https://doi.org/10.1186/1471-2148-7-40).

Nearby catalogue PR [#1099](https://github.com/vltanh/phylogenetics-open-questions/pull/1099) constructs independent FID bridges conditional on endpoint lengths. The 2005 projection constraint and this BAli-Phy release are the scope here.

Benjamin D. Redelings and Marc A. Suchard posed the question. The released implementation is credited to the BAli-Phy authors and contributors. The-Anh Vu-Le directed the source audit with OpenAI Codex assistance.
