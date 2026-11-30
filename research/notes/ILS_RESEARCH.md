# ILS research selection and remaining work

This work began with the theoretical ILS questions whose catalogue status was
`open` and whose `drafts` field was empty. The repository stores the requested
catalogue at `questions.tsv`; its contents, rather than a separate
`random-notes/` checkout, were used. Three agents investigated distinct routes
in parallel and then concentrated on the two with concrete, substantial results.

## Selected questions

| Priority | Question | Why tackle it | Result developed | Remaining scope |
| --- | --- | --- | --- | --- |
| 1 | `than2013.4` (2013), with related `than2014.1` | A specific inference rule can be tested exactly on the smallest nontrivial topology class; a failure or repair has direct algorithmic meaning. | Gene-diameter normalization is inconsistent; every positive gene-shape weighting fails at a common quartet law. A unique separable two-sided shape correction succeeds for every positive-edge rooted quartet. Exact gap formulas and strong-law theorems are supplied. | A separately recorded exact five-taxon computation defeats the same global correction; its formalization remains open here. Gene-tree estimation error, missing taxa, and empirical performance remain outside scope. |
| 2 | `allman2011-clades.8` (2011) | The authors explicitly ask for a full ideal and suggest a degree bound; an exact completeness certificate settles a whole model, not just additional examples. | Complete five-taxon caterpillar clade ideal, with affine equations and five quadratics plus four cubics in recovered coordinates. All quadratic invariants together are insufficient. | The pseudo-caterpillar ideal; the continuous-time coalescent construction is outside Lean's explicit polynomial-table model. |

Each selected question has its own directory, manuscript, Lean project,
independent exact checks, and Palomar challenge/solution package. The package
READMEs and CI report the verification status; source code without a successful
kernel check is not treated as a verified proof.

## Routes investigated and parked

### `allman2011-clades.4`: general branch-length identifiability

The five-taxon caterpillar calculation recovers `x`, `y`, and `z` by explicit
affine forms in its clade probabilities. This is a useful special case of
branch-length identification. It does not solve arbitrary species trees or
sampling several individuals per species.

In particular, one cannot simply apply the small-tree calculation to taxon
subsets: full-tree clade marginals do not directly supply the probabilities of
clades in restricted gene trees. That missing marginalization/identifiability
step was not established. The agent moved to the related explicit ideal
question, where completeness could be proved.

For the pseudocaterpillar, a separate exact rank calculation gives generic
parameter reconstruction away from the symmetric locus. The
[checkpoint](../../drafts/allman2011-clades.8-caterpillar-ideal/docs/pseudocaterpillar-notes.md)
records the missing saturation and ideal-completeness steps; this calculation
is outside the Lean-verified manuscript.

### `wascher2021.1`: multilocus MSC maximum likelihood

For a fixed locus length, a whole alignment is a finite-alphabet observation.
Independence between loci is enough for classical likelihood consistency
arguments; within-locus sites need not be independent. Moreover, taking a
one-site marginal is continuous. Separation from the closure of every wrong
one-site topology model would therefore imply separation of the corresponding
whole-locus models.

The missing step is the exact model-specific separation theorem. Generic
identifiability by itself does not rule out a true distribution lying in the
closure of a wrong model at boundary parameters. Published rank and tree-symmetry
invariants are a plausible route, with their original molecular-clock and
generic-parameter qualifications preserved. Neither that bridge nor the
original MSC integral model was formalized here. A theorem assuming the needed
separation would not settle the catalogue question. This route was parked and
effort transferred to the normalization problem.

Relevant primary sources are [Wascher and Kubatko (2021)](https://doi.org/10.1093/sysbio/syaa039)
and [Allman, Long and Rhodes, *Phylogenomic Models from Tree Symmetries*](https://arxiv.org/abs/2303.07383).
Growing locus lengths and separate locus-specific nuisance parameters require
additional arguments.

### A five-taxon limit of the quartet correction

An independent exact finite-history calculation found a positive-edge five-taxon
counterexample to applying the quartet correction unchanged to whole trees.
The explicit witness, rational expectations, and reproduction command are in
[`docs/five-taxon-obstruction.md`](../../drafts/than2013.4-normalized-mdc/docs/five-taxon-obstruction.md).
This result is recorded as a computational finding, not a Lean-verified theorem
or part of the Palomar claim. Formalizing its full history law and 105-topology
diameter calculation is the remaining work.

## Exclusions and provenance

`than2013.1` already had a claimed draft, and `degnan2015.1` already had a partial
draft, so neither was selected as a new unclaimed question. The papers and
catalogue were checked for the selected questions; this search is not a claim
that no unpublished overlapping result exists.

The two manuscripts cite the original questions and separate established
background from their proposed contributions. The work was directed by
The-Anh Vu-Le and developed with OpenAI ChatGPT agents. No independent human
review, author endorsement, or Palomar acceptance is claimed.
