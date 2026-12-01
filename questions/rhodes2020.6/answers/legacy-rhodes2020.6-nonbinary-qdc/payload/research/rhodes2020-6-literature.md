# Literature audit for rhodes2020.6: nonbinary QDC

Checked 29 November 2026 (client date). This is a bounded primary-source search, not a novelty certificate.

## Original problem and existing theorem

John A. Rhodes, *Topological metrizations of trees, and new quartet methods of tree inference*, IEEE/ACM TCBB 17(6), 2107–2118 (2020), DOI [10.1109/TCBB.2019.2917204](https://doi.org/10.1109/TCBB.2019.2917204), [open manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC7650847/).

Remark 16 explicitly proposes modifying QDC for nonbinary species trees by a near-equality cutoff on the three empirical quartet frequencies. Theorem 3 proves the original QDC algorithm consistent for **binary** rooted species trees with positive branch lengths, including independent quartet-informative taxon deletion. Theorem 2 already proves the exact quartet metrization for arbitrary phylogenetic trees, including multifurcations. Unresolved quartets contribute as separating **every pair** on their four taxa. Hence neither nonbinary quartet metrization nor the idea of a near-equality cutoff is new.

## Polytomy testing is established

Erfan Sayyari and Siavash Mirarab, *Testing for Polytomies in Phylogenetic Species Trees Using Quartet Frequencies*, Genes 9(3), 132 (2018), DOI [10.3390/genes9030132](https://doi.org/10.3390/genes9030132), [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC5867853/).

This gives and implements the quartet-frequency star-null test, with null probabilities (1/3,1/3,1/3). The test is applied around a supplied species-tree branch; its finite significance level does not itself supply an exactly consistent full nonbinary reconstruction algorithm. Any new treatment must credit this null criterion and the chi-square test rather than present them as a new discovery.

## Shrinking significance levels are also established

Elizabeth S. Allman, Hector Baños and John A. Rhodes, *NANUQ: a method for inferring species networks from gene trees under the coalescent model*, Algorithms for Molecular Biology 14, 24 (2019), DOI [10.1186/s13015-019-0159-2](https://doi.org/10.1186/s13015-019-0159-2), [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC6896299/).

Sections “Quartet distance with unresolved quartets” and “Statistical consistency” use the same all-pairs interpretation of a star quartet. Theorem 36 explicitly requires a sequence of significance levels alpha_m tending to zero, and proves that some such sequence gives consistent network recovery. Its unknown network is **binary**; the star-test level beta stays fixed because all true quartet star nulls are false. This is not a full hard-polytomy consistency theorem, but the core changing-threshold argument is prior work.

## Weighted QDC is close but assumes binary species trees

Samaneh Yourdkhani and John A. Rhodes, *Inferring Metric Trees from Weighted Quartets via an Intertaxon Distance*, Bulletin of Mathematical Biology 82, 97 (2020), DOI [10.1007/s11538-020-00773-4](https://doi.org/10.1007/s11538-020-00773-4), [arXiv manuscript](https://arxiv.org/pdf/2002.04564).

Theorem 5.3 explicitly assumes a **binary rooted metric species tree**. It establishes consistency of WQDC for topology and internal lengths through a distance method continuous at binary tree metrics. The development discusses nonbinary input trees and metrizations, but does not establish exact recovery of true hard polytomies by a data-size-dependent cutoff. Do not conflate consistency of metric approximation with eventual equality of nonbinary topologies.

## Current documented software

Official CRAN documentation:
- [QDC](https://search.r-project.org/CRAN/refmans/MSCquartets/html/QDC.html) exposes gene-tree input, taxon subset, distance method, unresolved-input treatment, and optional metric estimation; there is no species-polytomy cutoff argument.
- [quartetStarTest](https://search.r-project.org/CRAN/refmans/MSCquartets/html/quartetStarTest.html) implements the standard chi-square test with two degrees of freedom.
- [current full manual](https://cran.r-project.org/web/packages/MSCquartets/refman/MSCquartets.html) also includes NANUQ/TINNiK/ECToBlob polytomy routines; these must not be confused with a nonbinary QDC guarantee.

The QDC `omit` argument treats unresolved **gene-tree input**; it does not identify hard polytomies in the unknown species tree.

## Contribution boundary suggested by this audit

A defensible new package would provide an explicit universally valid cutoff schedule, full exact nonbinary reconstruction, and a quantitative or sharp characterization (e.g., necessary and sufficient cutoff scaling, finite-sample guarantees with heterogeneous missingness, or a matching lower bound). Label a generic star-test plus law-of-large-numbers argument as a routine completion of the source suggestion, and do not claim first discovery of polytomy tests or changing significance.

No direct published closure of the exact nonbinary-QDC question was found in the screened sources. Searches covered combinations of QDC, Quartet Distance Consensus, nonbinary/non-binary, polytomy, cutoff, shrinking threshold, consistency, and MSCquartets. Only primary articles and official author/package documentation were used for conclusions.

## Repository overlap

No exact-ID directory, historical path, research-document mention, or PR description for rhodes2020.6 was found in the 308-ref / 286-PR snapshot. Related rhodes2020.3 has existing PR34 and must remain separate. The complete exclusion matrix is in repository-audit.json.
