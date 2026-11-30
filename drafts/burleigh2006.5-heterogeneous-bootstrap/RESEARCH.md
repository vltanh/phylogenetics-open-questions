# Research and exclusion ledger

Audit date: 2026-11-29 (America/Chicago). The repository base was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection and repository search

The initial parent audit examined all 286 pull requests in all states, 308 local
remote refs, and 12,145 distinct historical text blobs. A refresh examined 333
remote refs and 8,682 Markdown, TeX, Lean, text, and TSV blobs; the selected
question ID appeared only in catalogue versions. The latest 100 pull requests
through #298 also had no selected-ID overlap. Literal question IDs were checked
in addition to filenames, branch names, PR titles, and bodies. `burleigh2006.5`
had no prior approach in that bounded search. This is a recorded search result,
not a proof that no equivalent work exists under any description.

The following candidates were excluded:

| Question | Reason |
| --- | --- |
| `burleigh2006.1` | Already approached in PR #237. |
| `burleigh2006.3` | Already approached in PR #189. |
| `burleigh2006.2` | Explicitly investigated and parked in PR #189, `burleigh2006.3-complete-coverage/docs/SELECTION_AND_REMAINING.md`, blob `12d7ac1d8c404d8ed7c11e0eeb55e4265ecc4421`; excluded despite lacking a dedicated directory. |
| `joly2009.4` | Already approached in PR #46, including arbitrary `(m,1,1)` sampling. |

No result for an excluded question is included in this submission.

## Primary sources establishing the literature answer

1. **Original request.** Burleigh, Driskell, Sanderson (2006), Discussion p.439,
   [doi:10.1080/10635150500541722](https://doi.org/10.1080/10635150500541722).
   The indexed primary PDF contains the proposal to assign different models or
   substitution parameters to different genes.
2. **Input-tree bootstrap realization.** McCann, Cotton, McInerney (2008),
   Methods / Supertree,
   [doi:10.1186/1471-2148-8-312](https://doi.org/10.1186/1471-2148-8-312).
   The primary full text specifies AIC model selection per gene family and
   resampled input gene trees for CLANN supertrees.
3. **Stratified realization.** Katz, Grant, Parfrey, Burleigh (2012), Gene Tree
   Construction and GTP Analysis,
   [doi:10.1093/sysbio/sys026](https://doi.org/10.1093/sysbio/sys026).
   Protein and rDNA loci use different substitution-model families; likelihood
   bootstrap trees are generated per locus, and one is sampled per gene for each
   GTP replicate.

These implementations answer the methodological existence direction. They do not
prove that every heterogeneous model choice yields calibrated support.

## Related work checked without relabeling it as a contribution

- Moore, Smith, Donoghue (2006),
  [doi:10.1080/10635150600920693](https://doi.org/10.1080/10635150600920693),
  pp.664-665: its procedure called “hierarchical” samples one tree from **each**
  source profile. The title alone would not establish gene-identity resampling.
- Seo (2008), [doi:10.1093/molbev/msn043](https://doi.org/10.1093/molbev/msn043),
  and the [PHYBASE author manual, §4](https://phylolab.franklinresearch.uga.edu/sites/default/files/manual_phybase_1.2.pdf):
  gene-plus-site resampling and separate tree inference are established methods.
- Kupczok, Schmidt, von Haeseler (2010),
  [doi:10.1186/1748-7188-5-37](https://doi.org/10.1186/1748-7188-5-37),
  compares separate likelihood-based gene analyses and heterogeneous simulation
  conditions. It is supporting context, not the decisive source for this closure.
- Simmons et al. (2019),
  [doi:10.1016/j.ympev.2018.10.001](https://doi.org/10.1016/j.ympev.2018.10.001),
  studies undesirable support behavior from site-wise resampling. Implementation
  of a procedure and reliable statistical coverage are separate questions.
- Kontorovich (2012), *Obtaining measure concentration from Markov contraction*,
  [author PDF](https://www.cs.bgu.ac.il/~karyeh/mark-conc2.pdf), Lemma 2.2 and
  Corollary 4.1: the product total-variation bound used here is prior mathematics.
  The bibliography and introduction of
  [arXiv:2409.10368](https://arxiv.org/abs/2409.10368) also identify that provenance.

Both web-search systems were used. Queries included the original titles,
“supertree bootstrapping gene-specific model”, “supertree bootstrapping GTR”,
“Turning the Crown Upside Down models”, and total-variation tensorization.
Primary methods sections were inspected instead of inferring procedures from
abstracts or search titles. PMC sometimes returned an automated access page;
indexed primary-text retrieval supplied the quoted section locations. No
third-party interpretation is needed for the two decisive implementation records.

## What this package adds

An accurate catalogue disposition; an explicit finite-kernel formulation with
different types at different loci; source-reviewed Lean proofs matching five
numbered paper results; and a transparent exact calculator for supplied profiles.
Neither the heterogeneous bootstrap method nor the sensitivity inequality is
claimed as a new discovery. The proof uses finite common mass directly.

## Further research boundary

The probability-law identity alone says nothing about model correctness or
frequentist calibration. Useful future questions include justified profile-error
budgets, linked-locus bootstrap laws, and behavior of specific estimators under
misspecified models. Those are not silently treated as solved by this package.
