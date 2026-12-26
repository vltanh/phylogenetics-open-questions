# Prior-work audit

Question: `gramm2003-consensus.20`. Original source: Jens Gramm, *Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data* (2003), definitions §§7.1–7.2, pp. 111–112, and §7.5, Question 3, p. 135. https://d-nb.info/973911271/34

Repository searches before branch creation: exact identifier in all-state PRs and branch names; default-branch code search. No competing PR or branch for .20 was found then. The default-branch research notes `research/notes/HARDNESS_TRIPLETS_AND_TRACES.md` and `research/pull-requests/28/HARDNESS_ROUND2.md` explicitly noted that unsigned directed hardness does not settle the signed formulation. PR #505 treats the companion FPT question .19, not this fixed-three hardness question. Other active sessions may publish overlapping work concurrently.

Primary mathematical source: David Bryant, *The complexity of the breakpoint median problem* (1998), Lemma 3 (Sankoff–Blanchette bound) and Theorem 4 (reduction from directed Hamiltonian circuit with median optimum exactly L iff yes), plus Lemma 6 on signs. https://gi.cebitec.uni-bielefeld.de/_media/teaching/2020winter/cg/b1998.pdf . This exact tight-bound property is essential; hardness of unrestricted median alone does not justify the reduction.

Related literature:
- Cunha et al., 2020, https://doi.org/10.1016/j.dam.2019.04.002 — closest-genome complexity; compare model and number of genomes.
- Bulteau et al., *Sorting by Multi-Cut Rearrangements*, Algorithms 14(6), 169 (2021), https://doi.org/10.3390/a14060169 — directed unsigned breakpoint formulation, not the signed fixed-end formulation here.
- Cunha, Sau and Souza (2024), Theorem 5.1, https://doi.org/10.1186/s13015-024-00269-z — cyclic role-balancing in median-to-closest reductions for other rearrangement distances; credit the general technique. In the signed breakpoint setting the key extra step is forcing the inter-copy bridges by saturation and showing positivity.

Targeted searches for signed breakpoint center/closest, three inputs, hardness, fixed endpoints, and median-to-center reductions did not locate a prior proof of this precise signed-three result. This is a provisional novelty statement, not an exhaustive publication-priority certification.

Scope: polynomial many-one reduction, NP membership, positive-input restriction, tight-radius restriction. No claim about the minimum number of inputs for hardness below three. No unsupported attribution of an already-published result as new.
