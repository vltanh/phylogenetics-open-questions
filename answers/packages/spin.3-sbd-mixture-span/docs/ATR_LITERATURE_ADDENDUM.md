# Focused ATR prior-work audit

This supplements `RESEARCH_RECORD.md`; it concerns the completed ATR argument,
not only the initial SBD selection. It does not change the theorem or its
source-reviewed, uncompiled Lean status.

## Exact claim audited

For every alphabet size `k >= 3`, every strictly positive fixed stationary
distribution `pi`, and every finite nonempty leaf set, the real signed span
over tree laws with positive nonsingular, stationary, reversible, mutually
commuting kernels is exactly the tensors whose singleton marginals are
`mass(p) pi` and whose two-leaf tables are symmetric. When `pi` may vary between
components, the singleton condition becomes equality of all singleton
marginals; pair symmetry remains. Eigenbases may vary between components.

## Findings that matter for priority

**The equations are known; the proposed contribution is their sufficiency.**
[Allman--Rhodes, *Phylogenetic invariants for stationary base composition*
(2006)](https://doi.org/10.1016/j.jsc.2005.04.004), Section 4, explicitly gives
both the singleton equalities and ATR pair symmetry, including extension to
arbitrary leaf counts by marginalization. See pp. 12--13 of the
[2004 author preprint](https://arxiv.org/pdf/q-bio/0407035). Section 4 constructs
some invariants, not a complete degree-one ideal or arbitrary-mixture span.
Its earlier discussion also explicitly distinguishes homogeneous GTR from
ATR: the common-rate-matrix condition imposes extra eigenvalue relations.
Credit this paper directly for the necessary constraints and model definition.

**The closest modern ATR paper does not state the full span result.**
[Casanellas--Homs--Torres (2024)](https://doi.org/10.1137/23M1605302),
[author PDF](https://mat.upc.edu/en/people/marta.casanellas/23m1605302-1.pdf),
Definition 3.3 and Section 3.1 fix an orthogonal eigenbasis `B` as well as `pi`.
Lemma 4.4 gives the star parametrization; Theorem 4.6 gives the general gluing
formula. Remark 5.12 explicitly characterizes the TN93 quartet linear spans
(84 dimensions across topologies, 80 on one topology). These
are important precursors to the present spectral and tree arguments. They do
not identify the signed span after allowing all compatible eigenbases, for
every positive `pi`, with only singleton and pair constraints. Neither the
fixed-`pi` completeness statement nor its variable-composition analogue was
found there. Section 6, pp. 1865--1866, still describes ATR model selection and
mixture spaces as a further research project. Avoid describing orthogonal
diagonalization, tree gluing, or TN93 quartet span computation as new.

**The familiar mixture-space theorems cover smaller model classes.**

| Primary result checked | Why it does not already give the claim above |
|---|---|
| [Matsen--Mossel--Steel 2008](https://doi.org/10.1007/s11538-007-9293-y), [author PDF](https://matsen.fredhutch.org/papers/matsen2008mixed.pdf), Propositions 14--15 | The complete uniform/nonuniform binary mixture dimensions are prior results. They do not cover `k >= 3`. |
| [Casanellas--Fernández-Sánchez--Kedzierska 2012](https://doi.org/10.1186/1748-7188-7-33), Theorem 17 | Its statement explicitly lists JC69, K80, K81, SSM, and GM. A definition or example of stationary models elsewhere does not extend that theorem to unrestricted ATR. |
| [Casanellas--Steel 2017](https://doi.org/10.1007/s00285-016-1055-8), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf), Section 5.1/Theorem 1 | Complete equal-input mixture spaces concern a restricted spectral family. Their additional linear invariants are not universal ATR invariants. |
| [Casanellas et al., arXiv:2505.20526](https://arxiv.org/pdf/2505.20526), [JSC DOI](https://doi.org/10.1016/j.jsc.2026.102610) | The examined preprint studies F81/F84 inside TN93, especially tripods and quartets. Its discussion and general framework do not prove the all-state, all-eigenbasis ATR span. |
| [Kagy--Sullivant, October 2026](https://doi.org/10.1007/s11538-026-01782-5), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13694390/), Theorem 2.6 and Corollary 2.7 | The new large-mixture result proves generic identifiability under rank/no-shuffling hypotheses and applies to equivariant DNA models. It is not an ATR mixture-span characterization. |

**Classical algorithms for invariants are not a located prior proof of this
formula.** [Cavender 1989](https://doi.org/10.1093/oxfordjournals.molbev.a040551)
gives a semigroup-based algorithm; [Fu--Li
1992](https://doi.org/10.1016/0025-5564(92)90045-X) gives a recursive construction
of linear invariants. Their author abstracts were checked, but their full
articles were not retrievable in this supplementary pass. Consequently this
audit does not make an exhaustive assertion about every lemma in those two
papers. A procedure for a specified transition semigroup is not, by itself, a
published characterization for the union of all common-eigenbasis ATR tree
models. [Štefankovič--Vigoda's mixture duality
theorem](https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf),
Theorem 4, concerns separating topology classes by linear tests versus mixture
non-identifiability. It does not compute the complete model-invariant space.
Claims that GTR has no informative *linear topology* invariant would likewise
not establish this theorem: topology-independent marginal invariants still
need to be characterized.

## Search coverage and conclusion

Both web search engines were used, following the primary-paper citation chain
and searching combinations including:

- `general time reversible linear invariants`, `GTR linear span phylogenetic`;
- `algebraic time reversible linear mixture`;
- `stationary mixture linear invariants phylogenetic`;
- `phylogenetic all linear invariants reversible`;
- `stationary marginal symmetry phylogenetic`;
- the exact titles of the classical construction papers.

The 2006, 2008, 2012, 2017, 2024, 2025/2026, and October 2026 primary texts
above were checked at the indicated statements and relevant sections. The
pair-symmetry testing literature also treats the constraints as established
necessary conditions; such tests do not prove that they exhaust linear
constraints on all higher-order tensors.

No published result matching the fixed-composition or variable-composition
ATR sufficiency statement was located. The defensible contribution wording
is: **a proposed complete characterization of the signed ATR mixture span by
previously known singleton and pairwise constraints**, with constructive
positive-kernel witnesses and a nonsingular-domain bridge. The
variable-composition result is a consequence of that characterization, not
an independent discovery of the marginal identities. This remains a bounded
literature audit, not a guarantee that no earlier proof exists.
