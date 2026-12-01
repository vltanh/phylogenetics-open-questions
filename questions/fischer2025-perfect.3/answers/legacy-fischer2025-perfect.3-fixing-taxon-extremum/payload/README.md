# The largest decisive quartet collection that fixing taxa fail to complete

In a phylogenomic study, loci are sampled on different subsets of the taxa, and each locus gives a
tree on its own taxa. The collection of taxon sets is *phylogenetically decisive* when, for every
binary tree on all the taxa, the restrictions of the tree to the sets determine it. Deciding this is
coNP-complete. Fischer and Pott (2025) introduced a test that runs in polynomial time, *fixing taxon
traceability*: a four-taxon set is declared known once some outside taxon completes it with four
known sets, and a collection passes when every four-taxon set becomes known. A collection that
passes is decisive, but a decisive collection can fail. For every `n ≥ 6` they constructed a decisive
collection on `n` taxa that fails the test and covers

  `C(n,4) − 3n + 13`

four-taxon sets, and conjectured that none covers more ([Conjecture 1](https://doi.org/10.1007/s11538-025-01457-7);
question `fischer2025-perfect.3` of the [catalogue](https://formal-phylogenetics.vltanh.me/#questions)).

This directory proves the conjecture, in a [paper](docs/paper.pdf) and in Lean 4 with Mathlib. So
when fewer than `3n − 13` four-taxon sets are uncovered, the fixing test decides decisiveness
exactly. OpenAI Codex found the proof, and no person has checked it. Every result of the paper is
proved in Lean by the paper's own argument; Lean's kernel checks every step, and every theorem
depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The paper and
the Lean code call a collection decisive when it has Steel and Sanderson's partition property, which
their theorem shows equivalent to the uniqueness of trees.

## Statements

The statements are in [`lean/palomar/FixingExtremum/Challenge.lean`](lean/palomar/FixingExtremum/Challenge.lean),
which imports only Mathlib. Its definitions are copied word for word from
[`lean/FixingExtremum/Defs.lean`](lean/FixingExtremum/Defs.lean). The taxa form a finite set `U` in
a type with decidable equality, a collection of loci is a finite set of subsets of `U`, and
`coveredQuartets U loci` is the set of four-subsets of `U` contained in some locus, each counted
once.

* `DecisiveCoverage U loci`: every partition of `U` into four nonempty blocks has a transversal, one
  taxon from each block, contained in a locus. Steel and Sanderson (2010, Theorem 2) proved that a
  collection has this property exactly when the restrictions of every binary tree to its loci
  determine the tree.
* `FixingStep U D D'`: `D'` is `D` with one set removed that some outside taxon fixes, its four
  replacements lying outside `D`; `FixingTaxonTraceable U loci`: fixing steps remove every uncovered
  four-taxon set.

```lean
theorem fischer_pott_maximum {α : Type*} [DecidableEq α] (U : Finset α) (hn : 6 ≤ U.card) :
    IsGreatest {m : ℕ | ∃ loci : Finset (Finset α), DecisiveCoverage U loci ∧
        ¬FixingTaxonTraceable U loci ∧ (coveredQuartets U loci).card = m}
      (U.card.choose 4 - (3 * U.card - 13))
```

| Theorem | In words | Paper |
| --- | --- | --- |
| `fischer_pott_maximum` | for `n ≥ 6`, the largest number of four-taxon sets that a decisive collection failing the test can cover is `C(n,4) − (3n − 13)` | Theorem 1.1 (a), (b) |
| `dense_fixing_iff` | a collection that covers more passes the test exactly when it is decisive | Theorem 1.1 (c) |
| `minimum_stable_deficit` | for `k ≥ 3` and `n ≥ k + 2`, the least size of a nonempty stable family of `k`-subsets of an `n`-set that contains no cut is `3(n − k) − 1` | Theorem 1.2 |
| `fixing_ends_with_largest_stable` | whatever the order of the steps, the family left when no step applies is the largest stable subfamily | Lemma 4.1 |

Subtraction is on `ℕ`, and it does not truncate under the hypotheses.

## How the proof works

The proof passes to what the fixing rule cannot fill. The uncovered four-taxon sets of a decisive
collection contain no *cut*: no partition of the taxa into four blocks has all its transversals
uncovered. A family is *stable* when, for every member `F` and every taxon `v` outside it, some set
`F − u + v` with `u ∈ F` is also a member; equivalently, no five-set contains exactly one member. The
fixing rule ends with the largest stable subfamily `D` of the uncovered sets, which still contains no
cut and is nonempty when the collection fails the test. The conjecture is thus the case `k = 4` of a
theorem about families of `k`-sets for every `k ≥ 3`: a nonempty stable family of `k`-subsets of an
`n`-set that contains no cut has at least `3(n − k) − 1` members, and the bound is sharp.

The lower bound is an induction on `n`. Remove a taxon `v` outside some member of `D`. If what
remains still contains no cut, induction applies, and every taxon lies in at least three members of
`D`. Otherwise some partition of the other taxa has all its transversals in `D`. In a largest block,
compare the taxa by their *profiles*, the `(k − 1)`-sets that complete them to members of `D`: two
taxa with different profiles force further members that contain both, and taxa with equal profiles
can be represented by one of them.

On `k + 2` elements the complements of the members of `D` are the edges of a graph, and the two
conditions say that the graph has no vertex of degree one and no cycle of length three or four. A
five-cycle, with the other vertices isolated, gives the minimum, and it is the only extremal family
up to relabelling. Cloning a vertex of the cycle adds three members at each larger order. Taken as
the uncovered four-taxon sets, these families are decisive collections on which the fixing rule
makes no progress, and they attain the bound.

## Status

[`lean/FixingExtremum/Main.lean`](lean/FixingExtremum/Main.lean) proves the main theorems, and
[`lean/palomar/FixingExtremum/Solution.lean`](lean/palomar/FixingExtremum/Solution.lean) restates
the four theorems of the Challenge word for word and proves them from the library, with no `sorry`.
The only `sorry`s of a build are those of the Challenge, which states the theorems without proving
them.

| Result of the paper | Lean | Module |
| --- | --- | --- |
| Lemma 2.1 | `restrict_stable`, `noCut_of_subset` | [`Restriction`](lean/FixingExtremum/Restriction.lean), [`Closure`](lean/FixingExtremum/Closure.lean) |
| Lemma 2.2 | `degree_at_least_three` | [`Degree`](lean/FixingExtremum/Degree.lean) |
| Theorem 2.3 | `stable_deficit_bound` | [`Main`](lean/FixingExtremum/Main.lean) |
| Theorem 3.1 | `stable_iff_complement_degrees`, `noCut_iff_no_triangle_no_fourCycle`, `stable_noCut_iff`, `stable_noCut_card_five_iff` | [`Girth`](lean/FixingExtremum/Girth.lean), [`Small`](lean/FixingExtremum/Small.lean) |
| Lemma 3.2 | `clone_stable`, `clone_noCut`, `clone_card`, `clone_degree` | [`Clone`](lean/FixingExtremum/Clone.lean) |
| Corollary 3.3, Theorem 1.2 | `minimum_stable_deficit`, `all_taxon_sets_attain`, `cycleFamily_unique` | [`Main`](lean/FixingExtremum/Main.lean), [`Sharp`](lean/FixingExtremum/Sharp.lean), [`Small`](lean/FixingExtremum/Small.lean) |
| Remark 3.4 | `eq_empty_of_card_le_succ` | [`Small`](lean/FixingExtremum/Small.lean) |
| Lemma 4.1 | `fixing_terminates`, `fixing_ends`, `fixing_ends_with_largest_stable` | [`Closure`](lean/FixingExtremum/Closure.lean) |
| Lemma 4.2 | `card_sections`, `sections_nonempty`, `sections_stable`, `traceable_implies_noCut` | [`Partition`](lean/FixingExtremum/Partition.lean), [`Taxa`](lean/FixingExtremum/Taxa.lean) |
| Theorem 1.1 | `decisiveCoverage_iff_noCut`, `fischer_pott_maximum`, `dense_fixing_iff` | [`Taxa`](lean/FixingExtremum/Taxa.lean), [`Main`](lean/FixingExtremum/Main.lean) |
| Remark 4.3 | `extremal_no_step` | [`Main`](lean/FixingExtremum/Main.lean) |

Beside the proofs, [`checks/verify.py`](checks/verify.py), which uses only Python's standard
library, counts the extremal families by exhaustive search. On six taxa it runs the fixing rule on
every one of the `2^15` families of four-taxon sets. On seven and eight taxa it searches for every
smallest stable family with no cut that contains one designated four-set, and compares the results
with every relabelling of the construction. It also checks the construction for `3 ≤ k ≤ 6` and
`k + 2 ≤ n ≤ 11`.

| Taxa | Largest number of covered four-taxon sets | Extremal families, labelled | Up to relabelling |
| ---: | ---: | ---: | ---: |
| 6 | 10 | 72 | 1 |
| 7 | 27 | 1,260 | 1 |
| 8 | 59 | 3,360 | 1 |

Different collections of loci can cover the same four-taxon sets; the last two columns count the
families of covered sets.

## Prior work

Steel and Sanderson introduced decisiveness and its partition characterization
([2010](https://doi.org/10.1016/j.aml.2009.08.009)), and Sanderson, McMahon and Steel studied the
limits that patchy locus coverage puts on phylogenomic inference
([2010](https://doi.org/10.1186/1471-2148-10-155)). Moan and Rusinko proved that `C(n,4) − (n − 4)`
covered four-taxon sets force decisiveness, and that this threshold is sharp
([2016](https://doi.org/10.2140/involve.2016.9.171)). Parvini, Braught and Fernández-Baca proved
that deciding decisiveness is coNP-complete ([2022](https://doi.org/10.1109/TCBB.2021.3128381)).
Fischer and Pott introduced fixing taxon traceability and the extremal construction
([2025](https://doi.org/10.1007/s11538-025-01457-7)). The fixing rule is the weak saturation
operation for 4-uniform hypergraphs (see Pikhurko, [2001](https://doi.org/10.1017/S0963548301004746)).

## Paper

[`docs/paper.pdf`](docs/paper.pdf), *The largest decisive quartet collection that fixing taxa fail
to complete*, writes the proof as self-contained mathematics; its Section 5 lists the Lean
declarations behind each numbered result. `latexmk -pdf paper.tex` in [`docs/`](docs) rebuilds it
from [`docs/paper.tex`](docs/paper.tex).

## Verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean                  # every declaration uses only the standard axioms
python3 scripts/sync_challenge_defs.py --check    # the Challenge's definitions are the library's
lake env lake comparator --config=palomar/FixingExtremum/comparator.json   # needs bubblewrap
cd ..
python3 checks/verify.py                          # the computations
```

Lean and Mathlib are pinned at `v4.37.0-rc1`. Comparator checks, with Lean's kernel and with NanoDa,
that the Solution proves exactly the Challenge.

The Palomar files are in [`lean/palomar/FixingExtremum/`](lean/palomar/FixingExtremum): the
Challenge, the Solution, the Comparator configuration and
[`formalization.yaml`](lean/palomar/FixingExtremum/formalization.yaml), the metadata for the
registry. A submission names `fischer2025-perfect.3-fixing-taxon-extremum/lean` as its project path.

## Layout

```text
lean/                          the Lean project
  FixingExtremum/
    Defs.lean                  the definitions of the statements, shared with the Challenge
    Base.lean                  profiles
    Restriction.lean           restriction to a smaller set of taxa; the step with equal profiles
    Degree.lean                every taxon lies in three members
    Partition.lean             transversals of a partition as independent choices from its blocks
    Profiles.lean              counting with profiles
    Equal.lean                 a class of equal profiles replaced by one representative
    Exceptional.lean           two unequal profiles in a block of two
    Arithmetic.lean            the inequalities of the counting
    Girth.lean                 families on k + 2 elements as graphs: the degrees
    Small.lean                 families on k + 2 elements: cuts, the five-cycle, below k + 2
    Clone.lean                 cloning an element
    Sharp.lean                 the sharp examples at every order
    Closure.lean               the fixing rule and the largest stable subfamily
    Taxa.lean                  from collections of loci to covered four-taxon sets
    Main.lean                  the lower bound and the main theorems
  palomar/FixingExtremum/      the Palomar submission
  scripts/                     the axiom audit and the check of the copied definitions
docs/                          the paper and its LaTeX source
checks/verify.py               the counts of extremal families by exhaustive search
```

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6.2), asked to solve an open question of the
catalogue, chose this one, found the proof, and wrote most of the Lean formalization, the
computations and a first manuscript. Claude Opus 5.5 (Anthropic), in Claude Code, laid the project
out for Palomar; wrote the definitions module, the Challenge, the Solution and the audit; wrote the
Lean proofs of Theorem 3.1, Lemma 3.2 and Section 4 of the paper, so that every proof follows the
paper's; and wrote the paper and this README. The `automation` section of
[`formalization.yaml`](lean/palomar/FixingExtremum/formalization.yaml) records how.

## License

Apache-2.0 ([`LICENSE`](../../docs/LICENSE)).
