# WITCH-NG consensus

[Liu and Warnow, Section 7](https://doi.org/10.1093/bioadv/vbad024) ask how an optimized dynamic program can speed up consensus. The [reference implementation](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/matching.rs) fills the rectangle spanned by compressed row and column coordinates.

The [source comparison](SOURCE_AUDIT.md) identifies the scoring convention and the related sparse algorithms. [Profile search](../../../questions/witch-ng.2.json) concerns the stage before consensus. The runtime comparison here leaves the choice of profiles fixed. [WITCH](../../../questions/witch.4.json) concerns the graph clustering heuristic replaced by the WITCH-NG dynamic program.
