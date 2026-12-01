# Source and verification report

Gramm lists the deletion-budget question in §10.1.2 on printed pp. 172–173. The input consists of complete ternary genotype rows. The budget counts whole individuals. It does not count edit distance, individual genotype entries, sites or segregating fragments. Eskin, Halperin and Karp explicitly prescribe an all-zero ancestor in their removal problem. The manuscript treats this convention and the free-ancestor perfect-phylogeny convention. [Gramm](https://d-nb.info/973911271/34) · [Eskin, Halperin and Karp, technical report, Lemma 2.1 and §6](https://digicoll.lib.berkeley.edu/record/134789/files/CSD-02-1196.pdf)

Gramm's discussion mentions an equivalence with Edge Bipartization. EHK Theorem 6.1 supplies the graph-to-genotype hardness direction. Wernicke's Theorem 7.9 gives a parameter-preserving reduction in the same direction, using auxiliary rows, and discusses the missing reverse direction on pp. 111–112. The present graph construction keeps precisely one row per edge and works after every subset of row deletions. The two-heterozygous certificate and the search over wide-row phase plans are the manuscript's contributions. Neither result supplies a general genotype-to-graph reduction. [Wernicke, §7.3.1](https://wwwmayr.in.tum.de/forschung/BFAM/material/snp_dipl.pdf)

The question ID and concept searches covered the pinned TSV, the integrated PR index and manuscripts, and the titles and bodies of all 676 open, merged or closed PRs in the first live snapshot. The adjacent Edge Bipartization question is gramm2003-consensus.35. Its published positive result applies on the graph family here. The primary-source searches used “Minimum Genotype Removal”, “Edge Bipartization”, “perfect phylogeny haplotyping”, row deletion and the two-heterozygous restriction. The references do not establish unrestricted deletion-budget tractability.

## Executed checks

- Two pdfLaTeX passes and PDF metadata inspection.
- The independent phasing oracle enumerates unordered binary-string pairs, tests the tree criterion directly and tries single-row deletions. It checked 13,216 combinations of input, root convention and budget on all sets of up to three distinct three-site ternary rows. All feasible outputs passed a direct check of the returned strings, the deleted indices and their budget.
- For all 64 labelled simple graphs on four vertices, direct colour enumeration supplied the optimum. The graph encoding and repair solver agreed in 176 budget and ancestor comparisons.
- The static Palomar metadata loader accepted the metadata. The Lean source checks found a module header on all five source files. Challenge and Solution signatures, metadata rows and comparator targets were matched textually. These checks run without elaborating terms.

## Lean source bridge

`Matrix` represents a homozygous bit by `some b` and a heterozygous call by `none`. Every individual has its own row index. The function `allele` turns an orientation into both resolved haplotypes. The predicate `fitsPhase` tests the four gametes, adding the zero observation when the ancestor is prescribed. The manuscript gives the laminar-family argument connecting this predicate to a tree. The predicate `clean` collects forced projections, and `respects` enforces the proposed wide-row phases. `plans` fixes every spare bit to obtain the exact exponent. `search` branches on the members of one conflict. `graphMatrix` places the common heterozygous site after the ordered vertex sites. Requiring the smaller endpoint first gives a finite simple graph without duplicated edge rows.

The five unfinished targets are `forced_criterion`, `small_conflict`, `plan_count`, `budget_algorithm` and `graph_restriction`. The sixth target, `graph_repair`, has an uncompiled proof script using `graph_restriction`. The manuscript supplies the operation count, the odd-cycle corollary and the tree construction. Lean, the axiom audit, Comparator and Palomar preflight have not run.

The Formal Phylogenetics project supplied the question catalogue and packaging conventions. OpenAI Codex researched the sources, developed the argument and reference implementation, and prepared the manuscript and uncompiled Lean files at the repository user's direction. The mathematical authors of the cited results are identified above. No independent review or author endorsement is recorded.
