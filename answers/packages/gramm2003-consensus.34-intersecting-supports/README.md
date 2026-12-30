# Genotype removal when repeated site pairs share a pivot

If a site $z$ satisfies $|(H_i\cap H_j)\setminus\{z\}|\le1$ for all distinct heterozygous supports, a repair with explicit haplotypes can be found or ruled out in $O(4^k\operatorname{poly}(n,m))$ time and polynomial space. Both free and prescribed ancestors are allowed. This includes odd cycles of arbitrarily many overlapping supports.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/gramm2003-consensus.34.json) · [Support component bound](../gramm2003-consensus.34-phase-obstructions/README.md)

## Scope

The pivot remains a site of every output haplotype. For distinct supports meeting in at most one site, the local obstruction bound is four. The wider class in Theorem 1 contains arbitrarily long odd cycles and uses signed vertex deletion after the local tests. The general parameter question in [Gramm, p. 173](https://d-nb.info/973911271/34#page=187) remains open here.

## Reproduction

```sh
python3 -B repair.py 1 222 100 010 001 --ancestor 000
python3 -B verify.py
```

In [repair.py](repair.py) each 2 denotes a heterozygous site. Supply equally long strings and a nonnegative deletion budget. Omit the ancestor to allow a free root. `repair` returns the deleted zero-based indices and a pair of haplotypes per surviving individual, or `None` if there is no repair. Instances without the required pivot raise `ValueError`. The [signed graph solver](signed.py) compresses deletion sets by integral vertex cuts, with protected site and reference vertices. The [tests](verify.py) compare explicit phase enumeration, checks over surviving subsets, odd cycles, duplicate rows, private sites, both ancestor conventions and exhaustive signed cuts.

## Proof map

Lean proves the projected diagonal and diameter arguments, the local constraints from sampled profiles, the equivalence of colorings before and after imposing signed constraints with fixed marks, and the flip criterion for iterative compression. The manuscript derives the profile and sampling hypotheses from the matrix and proves the graph construction, universal-site case, tree interpretation, flow algorithm and time bound. The executable search is separate from the Lean proofs.

The [definitions](lean/PivotPhase/Defs.lean) use `shared` for marks at the search node, `next` for another surviving distinct petal at a site, and `hit` for a retained exterior profile carrying 1. The [sample condition](lean/PivotPhase/Samples.lean) permits original unit witnesses for marks. [System](lean/PivotPhase/System.lean) glues color choices on a common set of sites, treating sites outside a petal as inactive there. [Paths](lean/PivotPhase/Paths.lean) applies to projections whose common diagonal is fixed or whose supports do not share any pair.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/PivotPhase/Solution.lean). The [Challenge](lean/palomar/PivotPhase/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `PivotPhaseChallenge` | Manuscript or source |
|---|---|
| `test` | Section 4, missing gametes and live sites |
| `sound` | Section 4, local coloring and inactive sites |
| `complete` | Section 4, local coloring and inactive sites |
| `triple` | Section 3, local restrictions |
| `small` | Section 3, local restrictions |
| `bound` | Section 3, local restrictions |
| `reduction` | Section 4, gluing and row vertices |
| `edge` | Section 4, gluing and row vertices |
| `gate` | Section 4, gluing and row vertices |
| `toggle` | Section 5, compression and branching |
| `separator` | Section 5, compression and branching |
| `branch` | Section 5, compression and branching |
| `chain` | Section 2, fixed-phase projections |
| `span` | Section 2, fixed-phase projections |
| `anchor` | Section 2, fixed-phase projections |
| `phase` | Section 2, fixed-phase projections |
