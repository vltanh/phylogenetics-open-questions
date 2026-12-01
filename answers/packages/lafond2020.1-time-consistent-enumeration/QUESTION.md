# Selection, provenance and remaining directions

**Result status: Claimed.**

## Catalogue target

`lafond2020.1` asks whether the 2020 reconstruction approach can efficiently list all, possibly exponentially many, time-consistent species trees. The source is Manuel Lafond and Marc Hellmuth, *Reconstruction of time-consistent species trees*, Algorithms for Molecular Biology 15, 16 (2020), DOI [10.1186/s13015-020-00175-0](https://doi.org/10.1186/s13015-020-00175-0).

The repository and literature searches found the original request and no earlier solution for the full time-consistent enumeration problem. Hernández-Rosales et al. use all-speciation triples under a duplication root to realize a triple set without transfer events. Ng and Wormald enumerate rooted trees that display prescribed rooted subtrees. The conditioning theorem here applies to an existing event-labelled gene tree and preserves its auxiliary timing constraints. [Triple realization, Theorem 9](https://doi.org/10.1186/1471-2105-13-S19-S6) · [Rooted subtree enumeration](https://doi.org/10.1016/0166-218X(95)00074-2)

## Why this problem was chosen

The six-year-old question has a polynomial decision oracle already available, making an extension-preserving reduction a plausible route to a high-impact enumeration result. The manuscript strengthens binary enumeration to every unresolved topology, with polynomial delay and no duplicate storage.

This agent initially investigated two older isometric-reconciliation questions, then stopped when primary sources showed they had been solved:

- `brejova2017.2`: Brejová and Královič (2020), [Algorithms 13(9), 225](https://doi.org/10.3390/a13090225), addresses root placements.
- `brejova2017.3`: Radoslav Chládek's 2019 master's thesis, *Algorithms for isometric gene tree reconciliation*, already gives the interval-length linear-programming formulation and unrooted variants. [University thesis record](https://www.dcs.fmph.uniba.sk/diplomovky/obhajene/Detail.php?id=454).

Neither duplicate investigation is submitted as a new result. Earlier GDL questions already investigated in the repository or previous sessions were excluded before assignment.

## Established and remaining work

The mathematical contribution is a positive-triple conditioning reduction, complete binary enumeration by prefix search, and a canonical-owner contraction construction covering all feasible unresolved topologies. It relies on, and credits, the source's GTC oracle, timing-graph characterization and closure under refinement, together with classical rooted-triple/BUILD facts.

The faster leaf-insertion prototype uses only a linear number of defining triples per prefix. Its finite tests and structural reasoning are included, but it is outside the main formal targets. Improving the conservative full-code delay bound, formalizing that acceleration, and enumerating reconciliation maps rather than just topologies are further directions.

The eight formal targets passed the pinned Lean build and default-kernel Comparator. NanoDa replay, human review and service submission remain pending.
