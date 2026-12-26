# Research selection and scope

Question `sanchez2024.2` was selected for a general theorem on arbitrary
multiplicities, following the first-round binary PLR counterexamples.
The original journal definitions were checked before formalizing: maps may
be arbitrary admissible ancestral maps, duplication vertices may be
nonbinary, and unsampled species are allowed. The all-root duplication
reconciliation used by the attainer is permitted.

## Established and verified

For nonnegative coefficients `a >= b`, all three requested diameter settings
now have exact formulas:

- Fixed species tree and multiplicities: `2aJ + 2b(k-1)`, where
  `J = sum_{v != root} max(m(v)-1,0)` and `k` counts represented species.
- Fixed species tree and `m` genes: `2a(m-1)h(S)`.
- Fixed species count `n` and gene count `m`: `2a(m-1)(n-1)`.

Every upper bound includes general ancestral reconciliations. The first
attainer is binary and preserves the same leaf-labelled topology in both
inputs. The size maxima are attained by concentrating genes at a deepest
species leaf, and then choosing a species caterpillar. The one-species case
has both cost components zero for arbitrary real coefficients.

The original PLR specialization is `1/2 <= alpha <= 1`. A fixed three-gene,
two-species binary example has `(P,L)=(1,3)` and proves that the fixed-profile
formula fails whenever `a<b`, including every `alpha<1/2`.

The full mathematical development and fifteen independent statement wrappers
have compiled in Lean with no solution holes or custom axioms. See
`VERIFICATION.md` for the native checks and blocked local Comparator run.

## Remaining work on the question

The actual diameters for `0 <= alpha < 1/2` remain undetermined here.
The counterexample establishes failure of the displayed fixed-profile formula,
not a replacement formula. No solution of the full catalogue row is claimed.
Weighted species edges and a separate all-species-surjective optimization
problem are outside the present theorem.

## Literature audit

Primary PLR journal article (2025):
https://link.springer.com/article/10.1186/s13015-025-00284-8
Theorem 3 treats one gene per species. Proposition 2 states upper bounds
3n-8 for ELRF and 2n-5 for LRF. The definitions allow general ancestral
vertex maps and duplications at the species root.

Primary LRF article (2022):
https://pmc.ncbi.nlm.nih.gov/articles/PMC9557742/
Lemma 5 and Theorem 1 give the island decomposition and the exact local
cost RF plus one for a pair of islands with disjoint label sets. Thus the
LRF diameter 2n-5 follows immediately from prior results and opposite
monochromatic binary trees with disjoint split sets. It is not a new
theorem to package as a research solution.

Primary ELRF article (2020):
https://link.springer.com/article/10.1186/s12864-020-07011-0
Its Lemma 5 gives e+e'+i as an upper bound and Figure 4 claims attainment
for a nine-internal-vertex pair. The mixed-tree contraction algorithm is
exact, but its extension to arbitrary pairs is an approximation. A
general all-n ELRF lower bound requires controlling intermediate
expansions and flips, and has not been established here.

Searches of the primary literature and the authors' current software
documentation did not identify a later polynomial ELRF algorithm or a
general sharp ELRF diameter result. This is a bounded search, not a claim
that no such work exists.
