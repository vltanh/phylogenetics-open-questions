# The cherry perfect phylogenies with the most unranked unlabelled resolutions

**Claimed for palacios2021.1.** The split (1,n−1) maximizes the number of compatible binary shapes for every n≥2. It is unique up to exchange, except for the tie with (2,2) at n=4. The maximum is the Wedderburn–Etherington number W(n−1). Theorem 3 determines all optimal assignments of sample counts on every fixed fully binary perfect phylogeny skeleton.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison and Lean scope](docs/REPORT.md)
- [Lean targets](lean/CherryExtrema/Results.lean) and [Palomar metadata](lean/palomar/CherryExtrema/formalization.yaml)
- [Attribution and verification](docs/CREDITS.md)

Run `python3 checks/verify.py` to reproduce the independent counting, graft recovery by image cardinality and weighted-skeleton checks. Five implementation proofs remain unfinished. Lean compilation, the axiom audit and Comparator were deferred.

[Standalone Palomar source at its immutable revision](https://github.com/vltanh/phylogenetics-open-questions/tree/2235f0464013b1a697a4dc033f4295105e594711)
