# Compressing low-state characters in local obstructions to perfect phylogeny

**Partial · bordewich2020.13 · duplicate vaniersel2019-third.1.** Dagstuhl problem 11 and the authors of the eight-state construction ask whether a gapless character profile with at most r states has bounded incompatible subprofiles for each r from four through seven. The known witnesses for these four alphabets have 5, 7, 10 and 13 characters. Arbitrarily large witnesses are known at eight states. [Dagstuhl list, p. 150](https://doi.org/10.4230/DagRep.9.10.134) · [van Iersel, Jones and Kelk, pp. 816, 821 and Theorem A.30](https://doi.org/10.1093/sysbio/syz009) · [Shutters, Vakati and Fernández-Baca, Theorem 7](https://doi.org/10.1186/1748-7188-8-11)

If p characters have at least four states, an incompatible profile has an incompatible subprofile of at most max(3,(2ʳ−1)p) characters. A polynomial compression for fixed r preserves feasibility for every subset of the high-state characters. For the two published endpoint lobsters and their specified interior splice, any common gapless character rejecting the splice requires eight states. This minimum holds for arbitrary characters on the full taxon set. It follows from a unique differing quartet and its ten-taxon restriction. A bound independent of p remains open for all four alphabets.

[TeX manuscript](docs/paper.tex) · [Four-page PDF](docs/paper.pdf) · [Lean definitions](lean/CharacterObstructions/Defs.lean) · [Lean statements](lean/CharacterObstructions/Results.lean) · [Palomar metadata](lean/palomar/CharacterObstructions/formalization.yaml)

## Checks

Run `python checks/verify.py` using Python 3. Direct checks covered 780 character/tree factor equivalences, 1,736 choices of retained high-state subfamilies, 69,485 quartet-support comparisons and 37,260 partitions on local representatives. The PDF built. Metadata, schema, static source-layout checks and shared-definition synchronization passed.

The nine uncompiled Lean implementations have nine explicit proof holes. Lean compilation, kernel audit, Comparator replay, registry submission and human peer review are pending.
