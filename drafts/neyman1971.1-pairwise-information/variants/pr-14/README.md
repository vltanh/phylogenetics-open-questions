# Exact information loss in three pairwise sequence comparisons

Question [`neyman1971.1`](../../../../questions.tsv), from Neyman (1971), asks what is lost when five site-pattern counts on three taxa are reduced to three pairwise difference counts.

**Verified research draft.** The complete Lean build, all 14 submission targets, standard-axiom audit, sandboxed Palomar statement comparison, Lean/NanoDa export verification, specification synchronization, and exact checker passed in [CI](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270422059/job/141369881402). The comparator returned `accepted`. See [the batch status](../../../../research/notes/GENE_TREE_ESTIMATION.md) for scope and review boundaries.

## Results

- The exact fibre is an integer interval in direction `(1,-1,-1,-1,2)`.
- At alignment length `n`, at most `floor(n/3)+1` tables have a given pairwise summary. The bound is attained for every `n`.
- Storing the all-equal count restores the complete five-count table.
- For any strictly positive five-category family and any `n >= 3`, pairwise counts are sufficient exactly when `p0*p4^2/(p1*p2*p3)` is constant across the family.
- The discarded conditional law is a one-parameter exponential family. Its exact conditional KL divergence is given by a finite partition-function formula.

These statements compare the five equality classes with pairwise sums. They do not assert that five equality counts retain all labelled nucleotide information in asymmetric models. The binary-state recovery phenomenon is prior work; the package explicitly cites Hobolth and Wiuf (2024) and classical algebraic statistics.

## Files and reproduction

- [Paper source](docs/paper.tex) and [paper PDF](docs/paper.pdf).
- [Definitions](lean/PairwiseInformation/Defs.lean), [fibres](lean/PairwiseInformation/Fibre.lean), [sufficiency](lean/PairwiseInformation/Main.lean), [conditional information](lean/PairwiseInformation/Information.lean).
- [Palomar Challenge](lean/palomar/PairwiseInformation/Challenge.lean), [Solution](lean/palomar/PairwiseInformation/Solution.lean), [comparator configuration](lean/palomar/PairwiseInformation/comparator.json), and [submission metadata](lean/palomar/PairwiseInformation/formalization.yaml).
- [Independent exact checker](checks/verify.py).

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/prepare_submission.py --check
lake env lake comparator --config=palomar/PairwiseInformation/comparator.json
cd ..
python3 checks/verify.py
```

The comparator uses its normal Linux sandbox and requires `bubblewrap` on `PATH`. Challenge theorem holes are intentional specifications; the library and Solution contain none.

Lean and Mathlib are pinned to `v4.37.0-rc1`. The exact checker passes 15,504 tables through length 15 and rational conditional-weight checks at lengths 3, 4, 9, and 30. Those checks do not replace the general proofs. The paper's verification table maps every numbered result to Lean declarations. Submission project path: `neyman1971.1-pairwise-information/lean`.

Prepared under the direction of The-Anh Vu-Le using OpenAI Codex; independent human review and exhaustive novelty assessment are not claimed. Apache-2.0, as in the parent repository.
