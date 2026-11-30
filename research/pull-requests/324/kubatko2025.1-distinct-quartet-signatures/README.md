# Counting and pooling distinct quartet likelihood signatures

**Status: Claimed.** Question [`kubatko2025.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv). The Lean proof draft has undergone source review; it has **not** been compiled or kernel checked.

[Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Lean proofs](lean/QuartetSignatures/Main.lean) · [Prior-work audit](docs/PRIOR_WORK.md)

For an arbitrary rooted binary species tree with `n` leaves, let `d(v)` be the depth of internal vertex `v`, with root depth zero. The number of distinct symbolic quartet likelihood calculations is

\[
U(T)=\binom{n-1}{2}+\sum_{v\text{ internal}}\left[\binom{d(v)}2-d(v)\right].
\]

The formula counts classes with the same retained branching-node identities, after putting their four tips in canonical order. This is the grouping relevant to independent node-age optimization in the common-population-size, clock-like model of [Kubatko et al. (2025)](https://doi.org/10.1093/evolinnean/kzaf008).

## Result and implementation

- Count all classes in **O(n)** arithmetic operations.
- Enumerate the `U` classes and their four disjoint clade slots in **O(n + U)** operations.
- Obtain exact sample multiplicities even with unequal within-species sample counts.
- Pool all **15 JC site-pattern counts** directly from subtree nucleotide counts, without enumerating species or specimen quartets.
- Establish the sharp general bound `U ≤ C(n−1,3)`, attained by caterpillars.

For eight species, the caterpillar has **35** classes and the balanced tree **15**, matching the published supplement. The five-species example with sample counts `2,2,1,1,1` has three classes of multiplicities **8, 6, 2**.

The result concerns symbolic parameter classes. Equal numerical ages at one optimization step are not merged. Varying population sizes along suppressed paths would require richer signatures. The reference program supplies enumeration and data pooling; it is not a complete inference optimizer.

## Run

Python 3.10 or later, standard library only:

```sh
python src/quartet_signatures.py --newick '(A,((B,C),(D,E)));'
python src/quartet_signatures.py --newick '(A,((B,C),(D,E)));' \
  --samples examples/sample_counts.json --enumerate
python src/quartet_signatures.py --newick '(A,((B,C),(D,E)));' \
  --alignment-json examples/alignment.json
python checks/verify.py
python lean/scripts/check_package.py
```

Input trees must be rooted and fully binary with unique leaf names. Newick lengths are accepted but ignored for the symbolic classes. Alignments use a JSON map from species to a list of equal-length A/C/G/T sequences. Internal IDs are preorder IDs; each output key identifies a balanced (`B`) or caterpillar (`C`) signature and its three retained nodes. Slot order is `(first cherry, second cherry)` for a balanced signature and `(outer tip, middle tip, cherry)` for a caterpillar. Pattern codes such as `0012` are canonical equality partitions of these four slots.

## Verification

The independent checker prunes every four-leaf subset of **192** unlabelled binary tree shapes through ten leaves (**28,478** species quartets), checks unequal-sample multiplicities, reproduces all seven source-table counts, and compares pooled patterns with specimen-quartet enumeration on **45** shapes. All checks passed. This is independent finite evidence alongside the general proof.

The Lean draft contains actual Boolean leaf selections, a pruning/suppression function, realization and classification proofs, the count formula, the count recurrence, the sharp upper bound and caterpillar attainment, and the four-slot algebra used by pooling. The shared definitions and all **seven** Palomar statement signatures match exactly. An independent agent reviewed the proof source and checked referenced APIs against the pinned Mathlib source. Compilation and Comparator were not run, as permitted by the task; source review is not kernel verification.

| Paper | Lean declaration |
|---|---|
| Theorem 1 | `quartet_realization`, `quartet_classification` |
| Theorem 2 | `quartet_depth_formula` |
| Theorem 3 | `quartet_recursion` |
| Theorem 4 | `quartet_upper_bound`, `caterpillar_quartets` |
| Theorem 5 | `four_slot_product` |

The runtime analysis and Python implementation are not formally verified. The paper states that boundary explicitly.

## Palomar package

Project path: `kubatko2025.1-distinct-quartet-signatures/lean`. The [submission folder](lean/palomar/QuartetSignatures/) contains `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml`. Lean and Mathlib are pinned at `v4.37.0-rc1`; the dependency manifest is included.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetSignatures/comparator.json
```

These are the remaining external validation commands, not claims of completed runs. The package is prepared for submission; it has not been submitted.

## Scope and prior work

The source leaves the arbitrary-shape count and efficient enumeration open. We found no later answer in the searches documented in [PRIOR_WORK.md](docs/PRIOR_WORK.md), and no previous repository attempt after reviewing all 286 PRs and 307 remote branches at the recorded snapshot. The draft claims a complete answer for the source's binary-tree symbolic grouping. Independent mathematical and kernel review remain pending.

Research directed by The-Anh Vu-Le; draft mathematics, code and manuscript prepared with OpenAI ChatGPT. Apache-2.0, under the repository license.
