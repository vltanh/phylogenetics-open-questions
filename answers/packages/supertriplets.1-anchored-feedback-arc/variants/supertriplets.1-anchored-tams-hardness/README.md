# Exact hardness of asymmetric triplet median supertrees with a common taxon

**Claimed — complete mathematical answer to supertriplets.1 with four locally verified Lean targets.**

The conjecture in §2.1 of [SuperTriplets (2010)](https://doi.org/10.1093/bioinformatics/btq196) is answered affirmatively. Its decision problem is NP-complete even with one resolved three-taxon source per pair of nonanchor taxa. Arbitrary polytomies in the output are permitted. For an arbitrary directed arc multiset, the optimum equals twice minimum feedback arc set size. Two opposite tie-breaks give a polynomial-time loss-nonincreasing caterpillar conversion.

## Prior work

[Bryant (1997), Theorem 2.17](https://ir.canterbury.ac.nz/server/api/core/bitstreams/9384ad0c-f1fd-4724-9266-4d93fcb4b95b/content) already used the common-taxon construction for maximum compatible rooted triples, crediting Tandy Warnow. [Lin et al. (2009)](https://doi.org/10.1186/1471-2105-10-S1-S8) and [Byrka et al. (2010)](https://doi.org/10.1016/j.dam.2010.03.004) study closely related objectives. The exact asymmetric loss with its intermediate cost for an unresolved candidate requires the rounding argument. Tournament FAS hardness comes from [Charbit et al. (2007)](https://doi.org/10.1017/S0963548306007887). No exact prior resolution of the asymmetric formulation was located in the search; novelty remains subject to review.

Catalogue snapshot 50a1da98a46b37e1828da75c20c819fc547e8276 records this question as open and without a draft. Main draft directory and all-state PR searches for supertriplets.1, SuperTriplets, and triplet asymmetric found no matching attempt. Related searches for feedback arc found unrelated PRs #22 and #391. Scope selected: species-tree/supertree hardness rather than open-ended empirical extensions.

## Deliverables

- [Manuscript](docs/paper.tex) (LaTeX source).
- [Definitions](lean/Tams/Defs.lean), [proof](lean/Tams/Main.lean).
- [Palomar challenge](lean/palomar/Tams/Challenge.lean), [solution](lean/palomar/Tams/Solution.lean), [Comparator configuration](lean/palomar/Tams/comparator.json), [metadata](lean/palomar/Tams/formalization.yaml).
- [Independent exhaustive check](checks/verify.py).

| Manuscript | Lean |
|---|---|
| Lemma 1, pair rounding | Tams.pair_rounding |
| Theorem 1(a) | Tams.rounding |
| Theorem 1(b) | Tams.injective_cost |
| Theorem 1(c) | Tams.threshold_equiv |

The paper's rank/side representation is exact on anchored triplets. The tree-view representation lemma and the complexity-theoretic corollary, including the published FAS hardness theorem, are justified in prose, not Lean. The optional DP complexity is also prose. The Lean proof is a manually reviewed draft; no compiler or Comparator run is claimed. Challenge holes are intentional, no proof holes are intended in Main/Solution.

## Reproduction

Run python3 checks/verify.py from this directory. The independent exhaustive check was executed on 74 tournaments and all 4, 26 and 236 rooted trees at the respective sizes (including polytomies); all equalities held. Run pdflatex on docs/paper.tex twice to produce the paper PDF (not included). From lean/, run lake update and lake build, then Comparator with the supplied JSON; these steps are pending, not reported as passed.

The package is laid out following fischer2025-perfect.3-fixing-taxon-extremum, with source submission files prepared but not yet certified for upload.
