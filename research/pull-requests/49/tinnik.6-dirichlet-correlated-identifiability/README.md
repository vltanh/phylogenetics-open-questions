# Generic tree-of-blobs identifiability under correlated inheritance

**Question:** `tinnik.6`, extending tree-of-blobs inference to other inheritance models.

**Result:** For each fixed vector of Dirichlet inheritance correlations, including mixed independent/common endpoints, the reduced unrooted tree of blobs of a rooted binary network of arbitrary level is generically determined by its quartet concordance factors. The same conclusion holds for each fixed finite mixture of such vectors sharing branch lengths and base inheritance parameters. Correlations and mixture weights need not be known for the population reconstruction.

The proof strengthens the published lowest-hybrid deletion witness. Give surviving original edges length `log 4`. The two parent-deletion networks then have different strict-cut CFs, each with excess in `[5/8,1]`, uniformly in correlation. Routing the single lineage at the retained hybrid with weight `1/3` produces three pairwise CF gaps of at least **1/12**. A concrete finite-program polynomial representation transfers this boundary witness to generic parameters.

The exceptional algebraic set can depend on the fixed correlation law. The result does **not** claim one generic set valid simultaneously for every correlation vector, a finite-sample testing guarantee, identification of the root, or identification inside blobs.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean entry point](lean/CorrelatedToB/Main.lean), with concrete routing, polynomial-program, and separation proofs.
- [Palomar Challenge](lean/palomar/CorrelatedToB/Challenge.lean), [Solution](lean/palomar/CorrelatedToB/Solution.lean), [Comparator configuration](lean/palomar/CorrelatedToB/comparator.json), and [formalization metadata](lean/palomar/CorrelatedToB/formalization.yaml).
- [Submission instructions](SUBMISSION.md).
- [Exact rational CF evaluator](checks/cf.py), [example](checks/sunlet.json), and [reproducible checks](checks/verify.py).

## Formalization boundary

**This is a source-reviewed, uncompiled Lean draft.** Lean, Lake, the kernel, Comparator, NanoDa, and the prepared axiom-audit script have not been executed, as requested. There are no admissions or added axioms in the proof modules or Solution; the Challenge has 18 intentional placeholders. The package is prepared for subsequent Palomar validation, not already submitted or machine verified.

The paper's numbered finite results 1–5 have the same hypotheses and conclusions as the 18 Lean targets. Theorem 6 is explicitly a **paper-only network application**. It uses the stated network-to-program construction, the published graph reduction and B-rule reconstruction, and a real-algebraic null-set argument. These dependencies are not encoded as assumptions asserting the desired conclusion or added as Lean axioms.

| Paper | Lean targets in `CorrelatedToB` |
| --- | --- |
| Lemma 1: routing | `draw_stochastic`, `route_permutation`, `routing_completion_mass`, `routing_vertices`, `single_lineage`, `independent_draw`, `common_pure_draw` |
| Proposition 2: finite programs | `program_polynomial`, `program_unitInterval`, `first_merger_mass`, `one_lineage_program`, `complementary_mergers` |
| Lemma 3: mixtures | `unique_bad_mixing`, `two_choice_gap` |
| Lemma 4: uniform witness | `long_cut_excess`, `bounded_gap` |
| Theorem 5: polynomial certificates | `finite_noncut_certificate`, `uniform_noncut_certificate` |
| Theorem 6: network application | Paper-only, with explicit dependencies |

## Exact checks

From this directory:

```sh
python3 checks/cf.py checks/sunlet.json
python3 checks/verify.py
python3 lean/scripts/check_sources.py
```

The supplied sunlet has CFs `(1/6, 1/3, 1/2)` under a finite mixture of correlations `0`, `2/5`, and `1`. The evaluator accepts rational edge survival probabilities `x = exp(-t)` and rational inheritance/correlation parameters, and computes the three population CFs exactly. Its input describes four selected leaves of a rooted binary network; the implementation retains all four original labels until an absorbing first merger. A topological processing-order argument is given in the paper. This is a reference implementation of probabilities for which a recursive algorithm was already published in Ané et al. (2024), not a new claim of the first correlated-CF algorithm.

The executed checks passed:

- 125 routing parameter/word-length cases, covering normalization, exchangeability, deletion consistency, and endpoints.
- 36 signed mixture-gap cases.
- 150 random four-taxon networks compared with an independently implemented displayed-tree oracle at common inheritance.
- 450 exact parent-edge processing-order comparisons.
- 150 finite-mixture comparisons.
- Exact shared-definition and theorem-header alignment for all 18 targets; no proof admissions or additional source axioms.

The recorded results are [checks/results.json](checks/results.json) and [lean/scripts/source-audit.json](lean/scripts/source-audit.json). These are finite computational and source checks, not a Lean kernel certificate.

## Source and novelty boundary

The tree-of-blobs characterization and graph witness come from Allman, Baños, Mitchell, and Rhodes, [The tree of blobs of a species network](https://doi.org/10.1007/s00285-022-01838-9), especially Lemma 1, Theorem 1(b), pp. 14–15, and Theorems 2–4. The witness does **not** assert that an arbitrary four-blob reduces to a level-one sunlet; the two terminal parent-deletion networks may retain complicated three-blobs.

The correlated model is from Fogg, Allman, and Ané, [PhyloCoalSimulations](https://doi.org/10.1093/sysbio/syad030). Ané et al., [Anomalous networks](https://doi.org/10.1007/s00285-024-02050-7), already provide Algorithm 1 for arbitrary-level correlated CF computation. Allman et al., [Beyond level-1](https://doi.org/10.1007/s11538-025-01545-8), Proposition 5.1, already establish generic tree-of-blobs recovery for displayed trees, independent inheritance, and common inheritance. Those endpoints and the existing computational algorithm are credited, not claimed as new.

The proposed extension is the full fixed correlation vector, its explicit uniform witness, and fixed finite mixtures with a shared latent component across hybrid vertices. Source review found no identical published theorem; this is a bounded literature review, not a certification of priority. The result extends the population theory underlying [TINNiK](https://doi.org/10.1186/s13015-024-00266-2); its finite-sample tests require separate analysis under the mixture model.

## Attribution and review

The-Anh Vu-Le; research draft prepared with **OpenAI Codex / GPT-6 Astra Pro**. Mathematical and source review was performed by collaborating AI agents. No human review, source-author endorsement, or completed formal verification is claimed. The directory follows `fischer2025-perfect.3-fixing-taxon-extremum` and retains its pinned Lean/Mathlib version.
