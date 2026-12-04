# Source and prior work

| Work | Location and scope |
| --- | --- |
| [Moret, Tang and Warnow](https://www.cs.unm.edu/~moret/poincare_survey.pdf), §§12.3.3–12.3.4 and 12.5, manuscript pp. 19–20 and 24 | The original DCM-GRAPPA scales direct local reconstruction. The final bullet asks for a wider integration of distances, ancestral optimization and multichromosomal methods. |
| [Tang and Moret](https://doi.org/10.1093/bioinformatics/btg1042), methods and results, pp. i305–i312 | Reports the first recursive implementation and simulations at 1,000 taxa. |
| [Kang et al.](https://doi.org/10.1371/journal.pone.0022483), Results and Discussion, Fig. 7 and Tables 1–4 | Later recursive spectral decomposition and iterative GRAPPA/COGNAC comparisons. [PR #1416](https://github.com/vltanh/phylogenetics-open-questions/pull/1416) records the published implementation for the distinct question rec-i-dcm3.3. |
| [Bergeron, Mixtacki and Stoye](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2017summer/bergeron_dcj.pdf), §2 and Theorem 1 | Defines the four DCJ moves on adjacencies and telomeres and their pairwise shortest-path metric for fixed marker content. |
| [Zhang, Arndt and Tang](https://pmc.ncbi.nlm.nih.gov/articles/PMC2792274/), Lemmas 4.2–4.3 and §4.2 | Uses the same local adjacency fixing for a constrained three-genome median. The present retraction applies to both endpoints of every branch, including links between two unobserved genomes. |
| [Xu and Sankoff](https://albuquerque.bioinformatics.uottawa.ca/Papers/RefConference/2008_Xu_Sankoff_b.pdf), pp. 25–37 | Decomposes multiple breakpoint graphs into adequate subgraphs for the circular median problem. |
| [Kováč, Brejová and Vinař](https://arxiv.org/abs/1012.0935), §3 | Uses candidate-state dynamic programming on a fixed phylogeny and local improvement. The exact all-topology reduction here has a total-edit budget parameter. |
| [Rearrangement small parsimony for natural genomes](https://doi.org/10.4230/LIPIcs.WABI.2026.15), §§3–5 | Uses a given topology, degenerate genomes and a different distance allowing unequal content. |
| [Dreyfus and Wagner](https://doi.org/10.1002/net.3230010302), pp. 195–207 | Exact graph Steiner algorithm used after the DCJ projection and score-budget reduction. |

Repository and all-state GitHub searches for the stable ID, DCM-GRAPPA, rearrangement disk covering and common DCJ adjacencies found no earlier answer for this ID. [PR #1256](https://github.com/vltanh/phylogenetics-open-questions/pull/1256) studies signed inversion medians on bounded common blocks. The present result applies to multichromosomal DCJ states with telomeres and any number of prescribed genomes.
