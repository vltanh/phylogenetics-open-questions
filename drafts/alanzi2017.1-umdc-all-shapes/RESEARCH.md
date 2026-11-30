# Selection, prior work and remaining scope

Research date: November 29, 2026.

**Partial:** `alanzi2017.1`. **Claimed (solved):** `alanzi2021.1`. The broad behavior question is not closed by the existence construction.

## Selected catalogue questions

The primary directory is for `alanzi2017.1`, from [Alanzi and Degnan (2017)](https://doi.org/10.1016/j.ympev.2017.07.017): explain the strong pseudocaterpillar bias of unrooted MDC observed in their rooting experiments. The catalogue already marked this broad question partial because [their 2021 paper](https://doi.org/10.1371/journal.pone.0251107) proved the five-taxon mechanism but only argued the extension to larger trees informally.

The same construction directly answers `alanzi2021.1`: prove that every species tree with six to eight taxa has branch lengths that mimic a misleading five-taxon caterpillar or balanced tree. One package contains the common result, avoiding duplicate papers or submissions for the related rows.

We selected this problem because the published strict quintet gap supplies a concrete starting point; the missing step is a finite-tree contraction theorem and an all-shape extraction argument. Its value is a general structural conclusion and an explicit witness construction, rather than another finite example. Parent-agent repository and PR checks found no previous package targeting these question IDs. The separate `stelar.2` joint-root-triplet work is a different score and is not reused here.

## What was already known

| Source | Established input | Treatment here |
| --- | --- | --- |
| [Alanzi–Degnan 2017](https://doi.org/10.1016/j.ympev.2017.07.017) | Rooting experiments and the request to explain UMDC shape bias | Original broader motivation |
| [Alanzi–Degnan 2021](https://doi.org/10.1371/journal.pone.0251107) | Five-tip caterpillar/balanced inconsistency and a larger-tree isolation strategy | Credited background; no novelty claim for the quintet result |
| [2021 correction](https://doi.org/10.1371/journal.pone.0256189) | First-author name and affiliation correction | Author credited as Ayed R. A. Alanzi |
| [Allman–Degnan–Rhodes 2011](https://doi.org/10.1007/s00285-010-0355-7) | Fifteen-cell unrooted quintet MSC laws | Explicit vectors, checked independently by labeled coalescent histories |
| [Górecki–Eulenstein 2012](https://doi.org/10.1007/978-3-642-32241-9_45) | Optimal unrooted-gene reconciliation and linear-time algorithms | Related root-movement background; the general optimal-rooting algorithm is not claimed new |
| [Kingman 1982](https://doi.org/10.2307/3213548) | Pair-merger process and classical collapse-tail analysis | Uniform isolation tail is credited, with its recurrence proof included |

Primary papers and their references were reviewed; a targeted search found no later general six-to-eight/all-shape theorem. This is a research search record, not a guarantee that no unpublished or differently indexed proof exists.

## New contribution

1. A count-level root-clamp argument handles every gene root inside a common pendant block. The resulting exact contraction identity minimizes over all actual edge rootings and retains arbitrary internal gene/species disagreement as a common additive term.
2. Every binary rooted shape with at least six tips has a caterpillar or balanced five-block pendant quotient. Six is sharp for this extraction criterion. This exhausts the six-to-eight gap and all larger taxon counts at once.
3. The witness is a different root of the same full unrooted species tree. The argument applies even when the correct unrooted topology is supplied.
4. Common-clade cancellation gives explicit linear score budgets, `2(n−2)` for a caterpillar core and `n−2` for a balanced core. The resulting sufficient isolation length is logarithmic in the number of taxa when the retained core lengths are fixed.
5. A finite-law argument transfers the published quintet gap to actual full-tree UMDC scores. Chebyshev and the strong law give a finite-sample upper bound on returning truth and eventual almost-sure exclusion, independent of tie-breaking.
6. A standard-library command constructs a same-topology wrong-root certificate and finite positive ultrametric branch lengths from an arbitrary input shape with at least six taxa.

## Scope and formal boundary

The mathematical application gives **existence of misleading positive finite branch lengths on every shape with at least six taxa**. Interior block lengths and retained core lengths may be chosen arbitrarily positive before choosing the isolation stems. This does not classify the entire branch-length parameter space or identify every global UMDC minimizer.

Every numbered paper statement has an exact Lean source counterpart. The finite-law theorem explicitly assumes the good-graft representation and conditional quintet cell identities. The paper then derives these inputs for the MSC using its population Markov property, independent branch processes and one surviving lineage at every block top. It also explains how an unlabeled pendant-pruning certificate selects literal labeled blocks covering the input tree.

The analytic tail theorem explicitly assumes continuity and the first-holding-time recurrence. Its proof derives the bound; no tail inequality is assumed. The first-holding-time derivation for the tree-valued MSC, the conditional quotient law and the labeled representative choices remain identified mathematical background/application steps outside the encoded stochastic process. They are not custom axioms or disguised claims of compiled formalization.

The sharp five-tip obstruction concerns extraction of the selected C/B cores only. No claim that five-tip pseudocaterpillar UMDC is statistically consistent follows from it.

## Review and remaining work

Three AI agents developed and cross-reviewed the combinatorics, stochastic transfer, source proofs and metadata. Review checked raw root movement, all-root coverage, conflicting internal blocks, the full-data bad-event budget, conditional law hypotheses, same-unrooted root membership, the finite-sample event direction and pinned Mathlib APIs. Independent exact checks cover the finite examples and compare separate score/rooting implementations.

The requested Lean compilation was omitted. Elaboration, kernel validity and an executed axiom/comparator audit remain unverified. No human line-by-line review, author endorsement, or Palomar registry submission is claimed. The broader `alanzi2017.1` request remains open beyond the quantified all-shape inconsistency mechanism: a complete account of all optimal shapes and all misleading parameter regions would require further work.

## Follow-up: complete five-taxon optimization

The requested continuation revisited the remaining five-taxon behavior. The primary-source audit found that the 2021 paper already discusses all within-caterpillar comparisons, while Allman, Degnan and Rhodes's [2018 split-probability paper](https://doi.org/10.1007/s11538-017-0363-5), Section 3, already proves the split orderings and exact polynomial boundary for greedy split consensus. Those published facts are explicitly credited and are not claimed as new discoveries.

The new contribution is an exact reduction of the **unrestricted rooted UMDC search** to a maximum-weight pair of disjoint cherry splits, with a nonnegative penalty that completely characterizes additional empirical ties. Generic tree enumeration and child-order cost invariance prove that the actual 105-candidate calculation covers every valid rooted five-taxon species tree. The result holds for arbitrary nonnegative data, including zero support; no favorable candidate restriction is assumed.

This reduction yields the complete expected global minimizers at every positive finite five-taxon MSC parameter assignment. A pseudocaterpillar uniquely selects truth. A balanced tree uniquely selects the pseudocaterpillar rooting of its own unrooted topology. A caterpillar selects one of two explicitly named pseudocaterpillars according to the sign of the credited split-greedy polynomial, with exactly both minimizing on its zero set. The negative region entails a wrong unrooted topology as well as a wrong root. Eighty-six positive polynomial certificates prove the law support and all residual comparisons directly in the source draft, and an independent rational polynomial checker verifies the identities.

A targeted primary-source search did not locate this complete UMDC matching/penalty characterization. Novelty is claimed for that full UMDC reduction and its rooted minimizer consequences, not for the previously published split-order boundary. The complete five-taxon analysis strengthens the broader question, whose all-n prescribed-length behavior remains **Partial**. The precise six-to-eight existence question remains **Claimed (solved)**.
