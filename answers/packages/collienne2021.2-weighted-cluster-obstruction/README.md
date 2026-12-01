# Every rank weight above one destroys the cluster property

**Status: Partial.** This directory addresses [`collienne2021.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv):
which weighted ranked-tree spaces preserve common clusters along shortest paths?
It excludes **every fixed rank-move weight `rho > 1`**, with an explicit family on
arbitrarily many taxa. The interval `0 < rho < 1` and the relationship with
shortest-path complexity remain unresolved here.

The [five-page paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the
construction and proof. The [Lean draft](lean/WeightedCluster/Main.lean) is complete
and source-reviewed, **uncompiled**. No kernel verification, executed axiom audit,
Comparator run, NanoDa run, external Palomar submission, or acceptance is claimed.

## Result

For every integer `k >= 1`, two ranked binary trees `T_k, R_k` on `k+3` taxa share
the cherry `C = {0,1}`. For NNI cost `1` and rank-move cost `rho >= 0`:

- Every path preserving `C` needs at least `k` NNI moves and `k` rank moves.
- An explicit preserving path attains cost `k(1+rho)`.
- An explicit unrestricted path uses `2k+2` NNI moves and no rank moves.

Thus when `k(rho-1) > 2`, **no shortest path preserves the shared cherry**. For each
fixed `rho > 1`, any integer `k > 2/(rho-1)` gives a counterexample. The loss caused
by preserving the cherry is at least `k(rho-1)-2`, and is therefore unbounded.
The paper also gives a finite-`k` multiplicative bound approaching `(rho+1)/2`.
The unrestricted distance is only bounded above; no exact formula for it is claimed.

This is stronger than failure of the usual all-shortest-paths property: even the
existence of one preserving shortest path fails. It warns against common-cluster
pruning in weighted shortest-path algorithms, without claiming a hardness result.

## Proof and formal representation

Trees are represented by their distinct ranked clades. The validity predicate
requires nontrivial clades on exactly the stated taxon set, a full root, and
ancestry compatible with rank. With `n-1` clades on `n` taxa this is the standard
binary hierarchy representation. An NNI changes exactly one clade, and contraction
of the corresponding consecutive-rank edge gives the same hierarchy; a rank move
swaps disjoint consecutive clades. These are literal ranked-tree moves.

The two universal lower bounds use simple potentials. Count the internal clades
that exclude taxon `0`; only an NNI can reduce that count, by at most one. On a
preserving path, track the rank of the unique cherry `C`; only a rank move can
change it, by at most one. The constructive paths are proved valid for arbitrary
`k`, rather than supplied as hypotheses. See the [formal correspondence](docs/formal-scope.md).

## Prior work and selection

[Collienne and Gavryushkin (2021)](https://doi.org/10.1007/s00285-021-01567-5)
posed the weighted cluster question and already proved that FindPath need not be
optimal away from weight one. That algorithm-specific failure is credited prior
work. [Collienne et al. (2021)](https://doi.org/10.1007/s00285-021-01685-0),
Theorem 2, already proved the strong cluster property at weight one.

The audit excluded the previously approached discrete-coalescent questions
[PR #208](https://github.com/vltanh/phylogenetics-open-questions/pull/208),
[PR #283](https://github.com/vltanh/phylogenetics-open-questions/pull/283), and
[PR #244](https://github.com/vltanh/phylogenetics-open-questions/pull/244).
No prior repository treatment of this question was found in the audited main
snapshot, 308 branch histories, or matching PRs. Primary-source searches did not
find the uniform high-weight obstruction proved here. This is a documented search,
not an exhaustive novelty guarantee. See [research-audit.md](docs/research-audit.md).

## Completed checks

- **7,564** path vertices reconstructed as valid binary coalescent histories, for `0 <= k <= 60`.
- **7,442** individual moves checked by an independent local binary-tree rotation/swap generator.
- **29** exact rational shortest-path comparisons in complete ranked-tree graphs on 4–7 taxa;
  the largest graph has **56,700** vertices. All preserving distances match `k(1+rho)`.
- Sixteen independent Challenge/Solution target headers match the proof library exactly;
  copied definitions are byte-identical. Proof-bearing source contains no admissions or added axioms.
- Toolchain and Mathlib lockfile pins and official v0.4 metadata schema checked.
- Mathematical cross-review by the coordinating AI agent covered representation, move legality,
  arbitrary-path lower bounds, and the uniform quantifier over `rho > 1`.

The exact [check output](checks/results.json) and scripts are included. These checks
are independent evidence and source checks, not Lean compilation.

```sh
python3 checks/verify.py --output checks/results.json
python3 checks/source_audit.py
```

## Palomar package

The [submission instructions](lean/palomar/WeightedCluster/SUBMISSION.md) identify
16 targets, the independent Challenge, the Solution, metadata, Comparator
configuration, and a prospective enforcing axiom audit. Lean and Mathlib are
pinned to `v4.37.0-rc1`; Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The following formal checks are prepared **but have not been run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/WeightedCluster/comparator.json
```

## Layout

- `docs/`: paper PDF/TeX, literature and repository audit, formal correspondence.
- `checks/`: independent exact checks, saved output, and static source audit.
- `lean/WeightedCluster/`: definitions, family validity, explicit moves, lower bounds, main results.
- `lean/palomar/WeightedCluster/`: Challenge, Solution, Comparator, metadata, submission instructions.
- `lean/scripts/`: copied-definition checker, target ledger, prospective axiom audit.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the argument, code and
manuscript, with independent mathematical review by the coordinating agent.
No human or original-author endorsement is claimed. Apache-2.0, matching the
[repository license](../../../LICENSE).
