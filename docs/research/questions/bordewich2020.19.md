# How many edits separate the inputs from one word?

[Jens Gramm](https://d-nb.info/973911271/34#page=98) asked whether Closest String with insertions, deletions and substitutions is fixed-parameter tractable in the distance bound. The [Dagstuhl working group](https://doi.org/10.4230/DagRep.9.10.134) asked about common supersequences, centers and medians for similar strings.

A center at radius $r$ can be found in $(r+2)^{O(r)}N^{O(1)}$ time on an arbitrary finite alphabet, with or without prescribing its length. Along a correct guess of the edit pattern of a shortest script to a solution, a failed comparison gives information about a missing edit. The proof handles ambiguity of placement by cutting alignments at period boundaries.

For a common supersequence the parameter is the largest number of insertions into any input. For a median it is the largest distance from a sum minimizer to an input, within a constant factor of the input diameter. The insertion problem is fixed-parameter tractable. For medians the answer is positive on fixed alphabets and W[1]-hardness holds on growing alphabets.

[Hexagon preprint](https://hexagonmath.org/abs/2701.00766v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00766v1) · [Paper](../../../answers/packages/bordewich2020.19-supersequence-radius/docs/paper.pdf) · [Source and checks](../../../answers/packages/bordewich2020.19-supersequence-radius/README.md) · [Source audit](../../../answers/packages/bordewich2020.19-supersequence-radius/SOURCE_AUDIT.md) · [Lean statements](../../../answers/packages/bordewich2020.19-supersequence-radius/CLAIM_MAP.md)

The [standalone package](https://github.com/vltanh/phylogenetics-open-questions/tree/d0197b50b7f57d6372b5962294c4ea7f14beaf4b) has project path `lean`. The [comparator](https://github.com/vltanh/phylogenetics-open-questions/blob/d0197b50b7f57d6372b5962294c4ea7f14beaf4b/lean/palomar/EditRadius/comparator.json) sits beside its Challenge, Solution and formalization metadata.
