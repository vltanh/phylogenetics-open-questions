# All minimum leaf removals for duplication-aware gene tree correction

**Question:** [`swenson2012-gene.1`](https://doi.org/10.1186/1748-7188-7-31), the request for all optimal removal subsets and bootstrap-guided choice between them.

**Result:** For arbitrary binary gene trees or forests reconciled with a fixed binary species tree, if the minimum number of removed gene copies is $k$, there are at most **$3^k$ distinct optimal deletion sets**. This bound is attained for every $k$, even by uniquely labelled single gene trees. A protected, first-deleted-witness search enumerates the complete family without duplicates in $O(3^k \operatorname{poly}(n,m))$ time. It also supports exact counts, deletion marginals, uniform sampling, and a specified bootstrap-support tie criterion.

This extends the published $3^k$ obstruction-branching algorithm of Dondi, El-Mabrouk and Swenson (2014). It **does not improve the decision exponent or settle kernelization**; `dondi2014.2` and `.3` remain open. Priority of the all-optima extension needs external literature review.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof library](lean/OptimalRemoval.lean), with [pure definitions](lean/OptimalRemoval/Defs.lean).
- [Palomar Challenge](lean/palomar/OptimalRemoval/Challenge.lean), [Solution](lean/palomar/OptimalRemoval/Solution.lean), [Comparator configuration](lean/palomar/OptimalRemoval/comparator.json), and [formalization metadata](lean/palomar/OptimalRemoval/formalization.yaml).
- [Executable solver](checks/solve.py), [independent verification](checks/verify.py), and [verification receipt](checks/verification.json).

## Scope and proof status

The input species and gene trees are rooted and binary. Gene-copy IDs are distinct; their species labels may repeat. The species tree is fixed. A correction removes individual gene leaves and suppresses unary vertices. A feasible corrected tree has no **non-apparent duplication**, meaning a duplication whose two child species sets are disjoint. Each tree in a gene forest is tested against the same species tree, and removals are counted across the forest.

The Lean draft proves the literal non-apparent-duplication witness condition in terms of gene and species fork descendant sets, persistence of that witness under further deletions retaining its three copies, the exact disjoint candidate partition, search correctness at an optimum budget, the $3^k$ bound, finite sharpness, marginal addition and finite score selection. The paper supplies the equivalence between ordinary rooted-tree LCA reconciliation and these fork certificates. Python checks that conversion independently. The rooted-tree constructor for the sharp family, resource bounds and random-sampling argument are paper proofs, not Lean tree-conversion or probability theorems.

**Lean sources are source reviewed and uncompiled.** There are 19 matching Palomar targets. The library and Solution contain no `sorry`, `admit`, extra axioms or native-decide shortcuts. Intentional placeholders occur only in Challenge. Static source checks are not compilation, kernel verification, axiom-audit execution or Comparator acceptance. The package is prepared for submission; no external submission has been made.

## Why recomputing obstructions matters

MD-consistency is not hereditary. Against `S=((a,b),(c,d))`, the tree `T=(((a1,b),c),(a2,d))`, with both `a` copies carrying species label `a`, is consistent: its root is an apparent duplication. Removing the two `a` copies leaves `((b,c),d)`, whose root is non-apparent. A fixed hypergraph of the original NAD triples would miss this obstruction.

The solver instead recomputes ordinary LCA reconciliation in every deletion state. Given a current NAD witness `(a,b,c)`, it branches into:

1. Delete `a`.
2. Retain `a` and delete `b`.
3. Retain `a,b` and delete `c`.

The first deleted witness copy assigns every optimal correction to exactly one branch. Protected/deleted conflicts are discarded immediately. The program does not use a final duplicate-removal filter.

## Run the executable

Python 3 with its standard library is sufficient. From this directory:

```bash
python checks/solve.py checks/example.json --all
python checks/verify.py
```

The supplied example has exactly three minimum corrections, each removing one copy. Its explicit bootstrap criterion selects deletion of `c` with score `19/20`; the other two optima score `3/10`. The output includes all-optimum counts, exact numerator/denominator deletion marginals, a uniformly sampled optimum and a bootstrap-best optimum.

Use `--max-k K` to cap the parameter search, `--all --limit N` to limit displayed corrections, and `--seed N` for reproducible sampling. A display limit does not truncate counting or change the family being analyzed. The prototype stores the nonempty decision tree, so its memory is exponential in $k$, as is the allowed preprocessing bound; the explicit output family can itself have $3^k$ members. Native nested-JSON parsing uses ordinary Python recursion and is intended for moderate-depth trees.

Input format:

```json
{
  "species": [["a", "b"], "c"],
  "gene": [
    [{"leaf": "a1", "species": "a"}, {"leaf": "c1", "species": "c"}],
    {"leaf": "b1", "species": "b"}
  ]
}
```

Use `"genes": [tree1, tree2, ...]` for a forest. An internal gene node may be written as `{"children": [left, right], "support": "0.95"}`. Species labels must occur once in the species tree; gene-copy IDs must be distinct across the forest. For convenience, a string gene leaf is given an automatically generated distinct copy ID.

## Bootstrap convention

Cardinality remains the primary objective. The secondary score sums the rational supports of original nonroot resolved forks that survive: both child sides and the outside of the clade, within the same family, retain a leaf. Support is attached to the original branching vertex; contracted edges are not summed onto a new edge. For a forest, the score is summed across families using each family's own outside set. Unspecified supports are zero.

This is an explicit tie criterion implementing the source authors' suggested direction. It is not a posterior probability or a guarantee of identifying the biologically misplaced copy. Exact counts and marginals continue to describe the entire cardinality-optimal family.

## Verification and formal alignment

The recorded run passed:

- **4,033 general instances**, including all ordered gene shapes through five leaves and every assignment of three species labels, plus reproducible larger cases.
- **135,178 deletion states**, comparing the search witness, ordinary restricted-tree LCA reconciliation, and the Lean fork-certificate interpretation.
- **5,101 complete optimal outputs**, with exact set equality and no duplicates.
- **136,145 witness/completion pairs**, checking that every feasible completion hits a current witness.
- Sharp $3^k$ examples for $1\le k\le7$, as both forests and single trees; nonheredity and bootstrap-selection examples.

| Paper result | Lean declarations |
|---|---|
| Persistent three-copy obstruction | `witness_distinct`, `restrictWitness`, `witness_must_be_hit` |
| Exact, disjoint branch families and counts | `candidates_partition`, `candidate_branches_disjoint`, `candidate_count_recurrence` |
| Terminal states and protected conflicts | `candidates_zero`, `candidates_conflict` |
| Complete optimum family | `search_eq_candidates`, `all_optimal_correct` |
| Sharp general upper bound | `search_card_le`, `all_optimal_count_le` |
| Extremal finite block family | `sharp_count`, `blocks_lower_bound`, `blocks_optimal_iff` |
| Exact marginals and secondary selection | `marginal_union`, `marginal_le_count`, `mem_best`, `best_nonempty`, `best_preserves_optimality` |

The environment is pinned to Lean/Mathlib `v4.37.0-rc1`, with the reference package's locked Mathlib dependency. From the repository root, run the static audit with:

```bash
python scripts/check_gdl_drafts.py swenson2012-gene.1-all-optimal-removals
```

If compilation is later requested, the project exposes `lake build` and an axiom-report script at `lean/scripts/Audit.lean`; neither command was run for this draft.

## Primary references

- Swenson, Doroftei and El-Mabrouk (2012), [Gene tree correction for reconciliation and species tree inference](https://doi.org/10.1186/1748-7188-7-31): source question and biological model.
- Dondi, El-Mabrouk and Swenson (2014), [Complexity and algorithms](https://doi.org/10.1016/j.jda.2013.06.001): Lemma 6 and Theorem 3 give the obstruction and existing $3^k$ decision algorithm.
- Beretta, Castelli and Dondi (2015), [Correcting gene tree by removal and modification](https://doi.org/10.1016/j.jda.2015.03.005): later removal inapproximability and modification hardness.

No changes to the unknown-species-tree inference problem, the known decision exponent, or polynomial-kernel status are claimed.

## Submission package

[Submission guide](SUBMISSION.md) · [Source archive](palomar-submission.zip) · [Archive checksum](submission.sha256) · [Source manifest](manifest.sha256) · [Package review receipt](checks/package_verification.json).
