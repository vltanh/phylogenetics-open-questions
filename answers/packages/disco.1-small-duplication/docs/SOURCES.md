# Sources for DISCO and ASTRAL-Pro under DLCoal

## Statistical question

[Willson, Roddur, Liu, Zaharias and Warnow](https://doi.org/10.1093/sysbio/syab070) pose the joint-model question after Theorem 1 on p. 614. Their Algorithm 1 on p. 612 detaches a smaller current child at a duplication. [Supplementary Figure S6](https://tandy.cs.illinois.edu/disco-suppl.pdf#page=17) illustrates how Pro can count a quartet missed by DISCO. The [pinned DISCO implementation](https://github.com/JSdoubleL/DISCO/blob/e22ded463331fa3c9dac01ed9416fce9755045b5/disco.py) compares cached child supports in `decompose`. On a binary input, `get_min_root` initializes with the input edge and traverses internal nodes, keeping the initial edge on ties. The paper specifies the starting edge in the results for this scan.

[Zhang, Scornavacca, Molloy and Mirarab](https://doi.org/10.1093/molbev/msaa139) define speciation-driven quartets and grouping by anchor LCA in Definitions 2 to 6. Their Algorithm 1 tests every edge and takes a strict improvement, so edge order resolves ties. See the [corrigendum](https://doi.org/10.1093/molbev/msab232). The [ASTER source](https://github.com/chaoszhang/ASTER/blob/6f987990e276c059598ee5ad037dda577bcef02c/src/astral-pro.cpp#L230-L255) uses reservoir selection via `rand() % bestcnt`. Uniform selection here assumes exact uniform draws. The finite-state implementation and seed behavior lie outside the theorem.

## Genealogy and tags

[Rasmussen and Kellis](https://doi.org/10.1101/gr.123901.111) sample a duplication and loss tree followed by a multilocus coalescent with a bound at the origin of each daughter locus. [Parsons et al.](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2) specify branch widths on p. 5. Their Definition 1 on p. 7 uses paralogy across the children of a gene-tree node. The true-root result uses this convention. In the leading histories, duplication is confined to terminal species branches, so these tags and the species-overlap tags agree at the historical root.

[Allman, Degnan and Rhodes](https://doi.org/10.1007/s00285-010-0355-7) give the MSC quartet law. [Markin and Eulenstein](https://doi.org/10.1093/bioinformatics/btab414) analyze uniform per-species sampling and all quartet copy combinations. DISCO pruning may select a fragment as a function of the genealogy, as in Proposition 2. [Hakim, Ratul and Bayzid](https://doi.org/10.1093/bioadv/vbae189) state consistency for correct roots and tags in Theorem 3. Their proof identifies a detached child with a daughter locus. Size-based pruning does not ensure this correspondence. Under the stated paralogy convention and with branch-specific population widths, the oracle row of Theorem 3 in this draft gives a negative result. An estimator given the complete locus partition is a different procedure.

## Mathematical provenance

The [oracle Pro construction](../../parsons2026.1-full-astral-inconsistency/docs/paper.tex) supplies the short internal-edge family, separation integral and rare-event estimates. The analytic argument in `Bias` uses the [oracle integral proof](../../parsons2026.1-full-astral-inconsistency/lean/LocusQuartets/Main.lean) for a variable coefficient. The counterexample uses the same unequal widths across rooting conventions. `Common` gives both cross contrasts. [The ASTRAL-Pro positive regimes](../../astral-pro.6-small-duplication/docs/paper.tex) give complementary sufficient conditions with parsimony rooting. The guarantee for ASTRAL-DISCO uses the fragment bound by a single species count.

Research direction by The-Anh Vu-Le.
