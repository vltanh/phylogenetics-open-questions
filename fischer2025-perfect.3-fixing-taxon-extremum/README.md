# The exact limit of the fixing-taxon test

**Catalogue question fischer2025-perfect.3.** On any set of $n\ge6$ taxa, the largest number of distinct quadruples that a decisive, non-fixing-taxon-traceable collection can cover is

$$
\binom{n}{4}-3n+13.
$$

Fischer and Pott conjectured this value after constructing a family that attains it. Thus, when fewer than $3n-13$ quadruples are missing, running the fixing-taxon test decides decisiveness exactly. At equality the test can miss a decisive collection. The number counts distinct four-taxon subsets covered by at least one locus. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Original conjecture and attaining construction](https://doi.org/10.1007/s11538-025-01457-7)

## Proof

Take the quadruples still missing after every possible fixing step. Each missing quadruple has a missing neighbor in every five-set containing it. Decisiveness implies that no four-way partition has every transversal missing. The proof removes one taxon. If a partition loses its last covered transversal, examine the largest block and record which triples complete each of its taxa to a missing quadruple. Two taxa with different records force another missing quadruple containing both. Taxa with identical records can be represented by a single taxon in the induction. These counts give the sharp lower bound on the number still missing. [Induction](FixingExtremum.lean) · [Profile counting](FixingProfiles.lean)

The argument proves a uniform theorem. On any $n\ge k+2$ vertices, for $k\ge3$, a nonempty stable family of missing $k$-sets containing no complete transversal system of a $k$-partition has at least $3(n-k)-1$ members. Start with the complementary triples of a five-cycle, duplicate a cycle vertex as many times as needed, and add $k-3$ common vertices to all missing sets. The resulting examples attain the bound for every allowed pair $(k,n)$. [Sharp construction](FixingPentagon.lean)

## Formal scope

Lean verifies the following theorems over arbitrary finite sets of labels.

| Theorem in the main file | Statement |
| --- | --- |
| `fischer_pott_maximum` | The displayed number is attained and bounds every decisive locus collection on which fixing fails. |
| `dense_fixing_iff` | Above that maximum, fixing completes exactly for decisive collections. |
| `minimum_stable_deficit` | The exact minimum in the uniform theorem for all admissible $k,n$. |

The formalization starts from the published four-way partition characterization of tree decisiveness. It defines coverage by subsets of actual loci, implements successive fixing passes, and proves order independence. The correspondence between the partition criterion and uniqueness of binary trees comes from Steel and Sanderson. [Main theorems](FixingExtremum.lean) · [Fixing procedure](FixingClosure.lean) · [Locus coverage](FixingTaxa.lean) · [Tree characterization](https://doi.org/10.1016/j.aml.2009.08.009)

On $k+2$ vertices the paper identifies the deficits with graphs having no degree-one vertex and no triangle or four-cycle. Lean checks the stability/degree equivalence. The short-cycle characterization and uniqueness of the five-cycle extremizer at that order have manuscript proofs. At seven and eight taxa the additional classification uses exhaustive enumeration. [Degree proof](FixingGirth.lean) · [Independent checker](verify.py)

## Reproduce

From this directory, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.Finset.Powerset Mathlib.Algebra.BigOperators.Group.Finset.Sigma
lake build
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The project pins Lean 4.37.0-rc1 and Mathlib. The Python checker uses the standard library. It inspects all 32,768 six-taxon quartet families using the original fixing rule. For seven and eight taxa it searches all minimum deficits containing a designated quartet, then compares them to every relabelling of the construction.

| Taxa | Maximum covered quadruples | Labelled maximizing coverage families | Isomorphism classes |
| ---: | ---: | ---: | ---: |
| 6 | 10 | 72 | 1 |
| 7 | 27 | 1,260 | 1 |
| 8 | 59 | 3,360 | 1 |

Different collections of larger loci can induce the same quartet coverage. The last two columns count the induced families of quadruples.
