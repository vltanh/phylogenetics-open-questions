# Sources for dalli2006.2

- Dalli, Wilm, Mainz and Steger, Bioinformatics 22(13), 1593–1599.
  The source's §3.1 Eq. (1) includes the three-vector structural
  score and the nucleotide substitution term. Equations (2a)–(2d)
  give the affine pair grid. Section 3.3 gives a profile sum score
  and occupancy-scaled profile-gap charges. Section 4.1.1 describes
  the variant with full-weight sequence similarity. Section 4.1.2
  records the simple substitution matrix, and §4.1.4 gives the default
  gap costs.
  Section 5 p. 1597 asks for a recursive step after the originally
  progressive method. [StrAl](https://doi.org/10.1093/bioinformatics/btl142)
- Gotoh, Comput. Appl. Biosci. 9(3), 361–370 (1993), System and Methods
  and p. 366, uses randomized bipartitions and group-to-group
  realignment. A later study benchmarks iterative protein alignment,
  and his 1999 review is the retrospective source cited by Dalli.
  These precedents concern the iterative framework. The present
  contribution is the StrAl-specific fixed-score descent witness,
  the certified suffix hierarchy, and its sharp input-driven depth.
  [Gotoh 1993](https://doi.org/10.1093/bioinformatics/9.3.361), [Gotoh 1996](https://doi.org/10.1006/jmbi.1996.0679), [Gotoh 1999](https://doi.org/10.1016/S0065-227X(99)80007-0)
- Kececioglu and Zhang (1998) introduce optimistic and pessimistic gap
  counting for alignment of alignments. Kececioglu and Starrett (2004)
  §§3–5 give the exact shape-state method and use optimistic bounds
  in shape search. Section 7.2 compares heuristic and true affine
  projected scores. The StrAl certificate uses a nested family of history
  budgets with a sharp sufficient suffix length for each charged pair event.
  [Gap approximations](https://doi.org/10.1007/BFb0030790), [Exact alignment of alignments](https://doi.org/10.1145/974614.974626)
- Katoh and Toh (2008), Methods, X-INS-i, uses a different four-way
  consistency function in RNA multiple alignment and iterative
  refinement. Will et al. (2012), Methods and supplement, use
  sequence-structure match probabilities and consistency in
  LocARNA-P. Both are prior uses of refinement in RNA alignment,
  with objectives distinct from the StrAl formula and profile surrogate.
  [MAFFT X-INS-i](https://doi.org/10.1186/1471-2105-9-212), [LocARNA-P](https://doi.org/10.1261/rna.029041.111)

The radical comparison implementation comes from the StrAl pair-arc package.
The implementation is identical to the code at the pinned revision, with the
docstring identifying that source. The raw gap-state bounds in
`kececioglu2004.3` count exact shapes using trailing gaps. The StrAl
certificate bounds the physical history required to recognize a
particular opening, then applies the bound in a strict-refinement sweep.
[Radical comparison source](https://github.com/vltanh/phylogenetics-open-questions/blob/6f47a117fef579efd60637263e4f123686b40619/answers/packages/dalli2006.1-arc-certified-hybrid/checks/radicals.py)
· [Gap-state bounds](../kececioglu2004.3-gap-state-bounds/RESEARCH.md)
