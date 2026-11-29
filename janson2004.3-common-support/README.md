# Common boundary supports in tree broadcasting

**Verified:** [CI run 46272074765, job 141374998867](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272074765/job/141374998867)
passed at commit `db9bc739e73e9a2f0654645b1a6c4de1831a0132` on 29 November 2026.
The Lean build, axiom audit, all eight Palomar statement comparisons, both Lean
and NanoDa kernel checks, and the independent finite checks succeeded. The
supporting proofs and Solution use no `sorry` or custom axioms; their only axioms
are `propext`, `Classical.choice`, and `Quot.sound`. See
[the verification receipt](lean/VERIFICATION.md) for source hashes and all 31
axiom reports. Challenge placeholders are intentionally separate from the proofs.

Question **janson2004.3**, from Janson and Mossel (2004), Remark 2.10: characterize
the finite-state transition matrices for which the root-conditioned laws on
some level of a regular rooted tree have the same support.

This directory gives a finite necessary and sufficient criterion for **every
finite channel and every finite branching degree**. The criterion depends only
on which transition probabilities are positive. It permits zero entries,
nonreversible channels, and reducible channels.

## Result

An exclusion position `(a, S)` means that some boundary is possible at root `a`
and impossible at every root in `S`. At height zero the positions are exactly
`I = {(a,S) : a ∉ S}`. A local rule computes the positions at the next height:
choose a possible state and an exclusion set at each child, and require every
forbidden parent to have all its possible successors excluded at some child.

These position families decrease. With `H = |I|`, they are stationary by height
`H`, and `H ≤ q·2^q` for a channel with `q` states. Therefore common support
occurs at some height **if and only if no singleton exclusion survives at height
H**. Failure has a finite certificate: a family contained in `I`, preserved by
the local rule, and containing at least one singleton exclusion.

The Lean statement refers directly to the actual finite broadcast probabilities:

```lean
theorem finite_channel_criterion (M : A → A → NNReal) :
    (∃ n, ∀ (a a' : A) (t : Boundary A B n),
      0 < boundaryProbability M n a t ↔ 0 < boundaryProbability M n a' t) ↔
    ∀ a a' : A, (a, {a'}) ∉ exclusions (B := B) (fun i j => 0 < M i j)
      (heightBound (A := A))
```

`boundaryProbability` is the finite product-of-sums expression summing over
hidden states. Its equality with the Boolean support semantics is proved,
rather than assumed. All state sets, depths, and branching degrees are quantified.

## Scope and prior work

The result addresses the exact finite-support question in
[Remark 2.10](https://arxiv.org/abs/math/0406447), not the general reconstruction
threshold. Janson and Mossel already explain how this support hypothesis extends
their erasure-noise argument. This work does not decide whether it is necessary
for non-erasure-robust-solvability or whether our height bound is optimal.

Subset constructions and finite fixed-point algorithms are classical in tree
automata. The proposed contribution is the pointed exclusion representation,
its exact connection to the probability law, the singly exponential height bound,
and the resulting obstruction criterion for the 2004 question. We found no later
work explicitly giving this answer; novelty remains subject to expert review.

This is an AI-generated research draft. The formal proof checks the mathematical
statements; it does not replace review of the source interpretation or novelty.

## Exact decision tool

The command takes the positive-entry pattern of a stochastic matrix, with states
numbered from zero. The first character of a row represents the transition to
state zero. Nonzero weights need not be supplied.

```sh
python3 checks/decide.py --rows 011,101,110 --degree 2
python3 checks/decide.py --rows 0111,1011,1101,1110 --degree 2
python3 checks/decide.py --rows 011,101,110 --degree 2 > result.json
python3 checks/check_certificate.py result.json
```

The first example returns `common_support: false` and a finite blocking
certificate, including a local witness for each of its positions. The second
returns `common_support: true` and `first_common_support_depth: 2`.
`verify_local_certificate` checks negative certificates without searching for
witnesses. The decision procedure has exponential dependence on the state count
and also depends on the branching degree; no polynomial-time claim is made.

```sh
python3 checks/verify.py
```

This compares the exclusion recursion with independent direct boundary-support
calculations for 1,059 channel/degree pairs and additional colouring examples.
These computations are not proof assumptions.

## Paper and proof correspondence

The manuscript is [docs/paper.tex](docs/paper.tex), with its compiled version at
[docs/paper.pdf](docs/paper.pdf). Each numbered result has a Lean proof:

| Paper | Lean declarations |
| --- | --- |
| Lemma 1: probability support | `probability_pos_iff`, `common_probability_iff` |
| Theorem 2: exact local recursion | `witness_zero_iff`, `witness_succ_iff`, `mem_exclusions_iff`, `common_iff_no_singleton` |
| Theorem 3: finite height test | `stationary_at_bound`, `stationary_add`, `heightBound_le`, `eventual_common_iff`, `finite_channel_criterion` |
| Theorem 4: obstruction criterion | `postfixed_subset_all`, `no_eventual_common_iff_blocking`, `matrix_obstruction` |
| Corollary 5: one-step criterion and replication | `common_one_iff`, `supports_replicate_iff`, `common_of_surjection` |
| Zero-pattern invariance | `supports_congr`, `common_congr` |

## Reproduction and Palomar package

Lean and Mathlib are pinned at `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py
lake env lake comparator --config=palomar/CommonSupport/comparator.json
cd ../docs
latexmk -pdf paper.tex
```

The Palomar project path is `janson2004.3-common-support/lean`. Its
`palomar/CommonSupport/` directory contains the standalone Challenge, the
Solution, the comparator configuration, and `formalization.yaml`. Challenge
placeholders are excluded from the solution proof. The shared-definition check
compares the Challenge's definitions with the library byte for byte and compares
all eight Challenge/Solution statement types.

The submission package is prepared for review; nothing has been submitted to an
external registry by this work.
