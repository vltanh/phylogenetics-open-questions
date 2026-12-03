# Draft Lean scope

| Manuscript claim | Target |
| --- | --- |
| Lemma 1, unique pairwise alignments, scores and source runs | source_pair_optima |
| Proposition 2, compatibility of disjoint full-height beams | full_beam_compatibility |
| Theorem 3 and Proposition 4, forced beams for both harvesting conventions and the padded scoring family | strongest_sources |
| Theorem 3 and Proposition 4, existence and incompatibility of completions | incompatible_completions |

Residues and columns use zero-based indices. Pairwise and multiple alignments are lists of columns with optional residues. Row projection erases gaps, preserving the input residue order. Full-height channels are exact substring occurrences with displacement at most the Swing threshold. The strongest source predicate uses maximal diagonal runs and allows every optimal traceback for each selected pair.

The Lean result specifies the stage-zero selection and the consequences for every valid completion preserving its beam. The paper uses the same exact matching and preserved cuts. No reproduction of ambiguous loop-counter behavior or of later optimization code is assumed.

All four library proofs and their Challenge counterparts are unfinished. The Solution references the library declarations. Compilation and Comparator were deferred.
