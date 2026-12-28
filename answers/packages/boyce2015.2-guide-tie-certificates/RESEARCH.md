# Guide ties and alignment stability

[Boyce, Sievers and Higgins](https://doi.org/10.1186/s13015-015-0057-1) distinguish repeated distances from selected ties on page 7. They also discuss input-order effects from asymmetric calculations.

The result applies to exact UPGMA and local rules preserving child alignments, including deterministic rules and sets of optimal paths. It considers all legal minimum choices. Input permutations in a particular implementation may realize fewer choices. Refinement that realigns existing columns, asymmetric distances and other guide algorithms remain outside scope.

[Gronau and Moran](https://staff.fmi.uvt.ro/~daniela.zaharie/bioinfo2016/proiecte/biblio/PhyloTrees/UPGMA_efficientImplem.pdf), Lemma 3.2, give the disjoint-swap principle. The proof uses it with persistence of strict incident inequalities. [Fernández and Gómez](https://doi.org/10.1007/s00357-008-9004-x) treat simultaneous ties by variable-group clustering. [Leal et al.](https://doi.org/10.1186/s13321-016-0114-x) study frequencies across alternative dendrograms. [Segura-Alabart et al.](https://doi.org/10.1093/bib/bbac312) discuss nonunique UPGMA outputs. The final-alignment test uses the additional information supplied by labelled profiles.
