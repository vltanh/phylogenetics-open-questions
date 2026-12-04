# A displayed subtree can escape every minimal cherry-picking sequence

This draft answers `kollmann2026.4`. With the minimal-sequence convention of the covering-number problem, a four-leaf binary tree-child network with one reticulation has a displayed three-leaf tree that none of its minimal cherry-picking sequences reduces. Four leaves is sharp for binary counterexamples. A five-leaf witness is normal and sharp in its two reticulations. [Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md)

If ineffective pairs are permitted, any binary tree-child network and rooted binary tree on a subset of its labels have a common sequence. The manuscript proves this separately and gives the length bound $n+r+m-2$ for $n$ input leaves, $r$ reticulations and $m$ target leaves.

## Exact checks

```sh
python checks/verify.py
```

Python 3.10 or later is sufficient. The checker exhausts the 8 and 160 complete minimal sequences of the two witnesses, checks all possible initial reticulation pairs, and computes the displayed trees independently by switching. It also checks ten sizes of the one-reticulation counterexample and 22 positive cases in a normal one-reticulation network. It verifies that the two counterexamples have a common sequence if ineffective pairs are admitted.

## Lean and Palomar

The Lean draft defines both cherry operations and a separate effectiveness predicate on a sequence. It represents displayed trees by hierarchies of clusters on their own leaf sets. Five statements with unfinished proofs cover the infinite family, sharp binary size, normal witness, positive one-reticulation normal case, and common reduction with ineffective pairs. Compilation and the Comparator are deferred.

[Standalone source archive](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS) · [Pinned toolchain](lean/lean-toolchain) · [Dependency manifest](lean/lake-manifest.json) · [Palomar metadata](lean/palomar/CommonCps/formalization.yaml)

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the source audit, witnesses, proofs, runnable checks and Lean drafting.
