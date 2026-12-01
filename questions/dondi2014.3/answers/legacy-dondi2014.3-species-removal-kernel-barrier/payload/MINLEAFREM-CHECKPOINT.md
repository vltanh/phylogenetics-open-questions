# MinLeafRem continuation checkpoint

**Status: Partial.** The package proves a kernelization barrier for MinSpecRem. It does not settle polynomial kernelization for MinLeafRem parameterized by the number of individually deleted gene-leaf occurrences.

## Original target and later literature

Dondi, El-Mabrouk and Swenson, *Gene tree correction for reconciliation and species tree inference: Complexity and algorithms*, Journal of Discrete Algorithms 25 (2014), 51–65, DOI [10.1016/j.jda.2013.06.001](https://doi.org/10.1016/j.jda.2013.06.001), asks in its conclusion whether both MinLeafRem and MinSpecRem admit kernels. Section 5.1 gives the three-way bounded-search algorithm with deletion budget as parameter. [Author manuscript](https://www.lirmm.fr/~swenson/papers/2014-DondiReconciliationComplexityAlgorithms.pdf).

Beretta, Castelli and Dondi, *Correcting gene tree by removal and modification: Tractability and approximability*, Journal of Discrete Algorithms 33 (2015), 115–129, DOI [10.1016/j.jda.2015.03.005](https://doi.org/10.1016/j.jda.2015.03.005), proves logarithmic inapproximability of MinLeafRem even when each species occurs at most twice. Its removal sections and conclusion do not give a kernel result. [Accepted manuscript](https://boa.unimib.it/retrieve/handle/10281/106280/191885/JDA-Reviewed.pdf).

Targeted searches for MinLeafRem, minimum leaf removal, kernel, kernelization, and polynomial kernel found no additional kernel result. This is a search checkpoint, not an assertion that the literature search is exhaustive.

## Why the existing lower-bound routes do not transfer

1. The SAT-to-MinSpecRem construction in this package deletes one literal *species* per variable. A false literal can occur in arbitrarily many clause blocks. Deleting all those occurrences costs an unbounded number of individual leaf removals. Thus the construction does not give a parameter bound polynomial in the number of SAT variables for MinLeafRem.

2. In the 2015 Set Cover reduction, let `p` be the number of sets, `q` the universe size, and `h` the cover size. The construction sets its amplification constant to `a = p²q²`. Lemma 5 produces a leaf-removal solution of size

   `a h + q(p − h) + pq = (p²q² − q)h + 2pq`.

   This depends on both `p` and `q`. Consequently this published reduction does not by itself transfer a kernel barrier parameterized only by universe size, or only by number of sets. Treating the approximation reduction as a suitable polynomial-parameter transformation would leave a gap.

3. A proposed shared-master-leaf SAT construction puts clause tests on a gene-tree spine. It fails because labels introduced by an earlier side subtree remain present in the master-containing child of later tests. They can restore apparentness at a later clause even after the corresponding master occurrence was deleted. A correct replacement has not been found.

## Structural observation established during the exploration

Deleting one gene-leaf occurrence can turn at most one surviving formerly apparent vertex into a non-apparent vertex. To see this, let the removed occurrence have label `x`. Only its ancestors can change child label sets. Among those ancestors, let `v` be the lowest one whose other child contains another occurrence of `x`, if it exists. Below `v`, no child intersection contains `x`. Above `v`, the child on the removed leaf's path still contains the occurrence from the other child of `v`. Thus an intersection can lose `x` only at `v`. No other label changes. If `v` is suppressed, there is no affected surviving vertex. A former speciation remains a speciation or is suppressed, since its two retained child label sets remain separated by the same species-tree split.

It follows that a sequence of `k` leaf deletions creates at most `k` new non-apparent duplications, counting creation events. This observation does not bound the number of original obstructions, does not give a safe polynomial-size replacement rule, and is not presented as a kernel theorem. It has not been added to the Lean targets or numbered manuscript results.

## Remaining gap and disposition

A polynomial kernel requires safe reduction rules controlling both original obstructions and the apparent vertices that may lose their final overlap. A lower bound requires a composition or parameter transformation whose individual-leaf budget is independent of the number of source constraints. Neither has been established. The focused continuation stops here; the original question remains **Partial** rather than solved.
