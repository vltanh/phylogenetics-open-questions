# Prior work and selection

Catalogue row: supertriplets.1, 2010, theoretical open problem, §2.1 p. i117, DOI https://doi.org/10.1093/bioinformatics/btq196.

Repository audit: questions.tsv (blob 50a1da98a46b37e1828da75c20c819fc547e8276) had empty known/drafts/works columns for the question. The integrated question-path map, recursive main tree, PR search by exact identifier and phrase searches for triplet asymmetric median / anchor triplets returned no matching package or PR. This is not a guarantee against concurrent unindexed branches.

Literature audit:
- Ranwez, Criscuolo, Douzery (2010), https://pmc.ncbi.nlm.nih.gov/articles/PMC2881381/ §2.1 explicitly conjectures TAMS hardness. The asymmetric loss is 2 for conflict and 1 for unresolved candidate against resolved source.
- Triplet supertree heuristics for the tree of life (2009), https://pmc.ncbi.nlm.nih.gov/articles/PMC2648750/ Theorem 1 establishes hardness for maximizing displayed triplets among fully binary trees. This is already sufficient for binary-output TAMS, but not a proof for unresolved outputs.
- Karp (1972), https://doi.org/10.1007/978-1-4684-2001-2_9 establishes feedback arc set NP-completeness; the order equivalence follows from topological sorting.
- Triplet MaxCut (2016), https://doi.org/10.1111/2041-210X.12606 discusses maximum weighted compatible triplets, not the fan-sensitive objective.
- Searches for exact problem name plus NP-hardness, asymmetric triplet supertree hardness, and feedback arc set with phylogenetic triplets did not surface this explicit anchored reduction. No claim of exhaustive literature coverage.

Selection: full original conjecture with a short verifiable proof and an exact weighted strengthening, rather than a fixed-size instance. The proof also explicitly handles polytomies.
