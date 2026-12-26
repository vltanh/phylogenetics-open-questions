# Mathematical and source review record

## Status

This is an **agent-reviewed, uncompiled Lean draft**. No Lean elaboration, kernel
checking, axiom-dependency execution, Comparator/NanoDa run, external submission
or human mathematical review is asserted. Development and Solution sources have
complete draft proof terms and no admitted proofs or new axiom declarations.
Only the independent Challenge has 34 intentional theorem placeholders.

The research agent wrote the block model, matching marginals, stability bridge,
compact recurrence, score and oracle modules. The coordinating agent separately
wrote the bounded-sample concentration module and manuscript. Each reviewed the
other's mathematical work. The coordinating agent also inspected the other core
proofs and independently reran the exact verifier. Both agents reviewed the
paper-to-theorem correspondence. All six PDF pages were rendered and inspected.

## Mathematical review

1. **Actual match marginals.** `PairAlignment` is an increasing partial matching.
   Its one-use constraints imply row and column indicator sums at most one.
   Averaging finite nonnegative weights gives exactly the source block invariant;
   `normalizePosterior` supplies the conditional distribution from positive total
   raw path weight. Empty matching states and empty residue types are allowed.
   Transposed orientations and identity self blocks are separate source conventions.
2. **Closure and stability.** Every intermediate block product is nonnegative and
   doubly substochastic, and resets preserve those per-block properties. The total
   mass of a whole residue row or column is at most the number of sequences.
   Expanding the two-product difference, applying the entry bound, and dividing by
   that number gives factor two without a length factor. Both self-block errors
   are zero. Iteration uses closure at every step.
3. **Concentration.** Uniformity is the expectation identity for every real
   observable on the finite sequence population. Measurability, independence and
   bounds in `[0,1]` produce centered sub-Gaussian variables with parameter `1/4`.
   The sum MGF bound gives both tails; a finite union bound handles all coordinates
   without asserting independence across entries. `posterior_anchor_concentration`
   instantiates the observables with actual anchor products. Its strict `epsilon>0`
   excludes identity-block entries from the bad event, exactly as in the paper.
4. **Exact factorization.** `AnchorColumn` is the sigma type of actual residues in
   every sampled anchor occurrence; its cardinality is the sum of their lengths.
   Pair transpose symmetry gives the initial Gram identity. Expanding the doubled
   feature core yields `(C^2-D^2)/n`. Block diagonality makes `D^2/n` disappear from
   the reset, and the new diagonal correction restores whole identity blocks.
   Core and diagonal symmetry propagate; no positive-semidefinite core is assumed.
5. **Scores and ties.** The profile identity sums cross-profile feature products;
   owner disjointness removes the diagonal correction. Finite pair counts bound
   score errors. Two such errors bound optimizer regret, and the safe candidate
   screen has four-error regret. Strict separation from all genuinely suboptimal
   candidates recovers every tied true optimizer; approximate score ties alone
   are not assumed to agree with true ties.
6. **Oracle boundary.** One-letter partial-matching distributions realize every
   scalar in `[0,1]` in the stated oracle class. An unseen single edge changes the
   target by `2/n`; a clique of `m` unobserved sequences changes it by `m/n` while
   leaving anchor-incident queries unchanged. The triangle inequality forces half
   the separation as one completion's error. No shared fixed-HMM realization is
   claimed for these independently specified pair distributions.

## Source-level API review

Selected call shapes were checked against Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, used with Lean `v4.37.0-rc1`:

- `hasSubgaussianMGF_of_mem_Icc`, `HasSubgaussianMGF.sum_of_iIndepFun`,
  `HasSubgaussianMGF.measure_ge_le`, negation and independent function composition;
- `measureReal_mono`, finite-union bounds and finite measurable observables;
- partitioned matrix multiplication, transpose, scalar multiplication and
  associativity identities used in the compact recurrence;
- `Fintype.sum_sigma`, `Fintype.card_sigma`, finite subtype sums, finite Boolean
  sums and finite absolute-sum bounds.

Source review corrected a Boolean-sum namespace, transport direction in a clique
proof, and a fragile inverse-factor simplification. It is not a substitute for
elaboration, so implementation/API defects may remain until a future Lean run.

## Computational evidence

`checks/verify.py` records **8,988 passed exact rational assertions**, including
64 literal HMM path distributions compared with forward/backward marginals,
159 exact compact-versus-dense round comparisons through three rounds, 21
all-anchor exact-fallback comparisons, repeated and empty anchors' residue types,
block invariants, input-preserving profiles, SP feature sums, score/tie bounds and
both oracle completions. The coordinating agent reran the same verifier and
obtained the same report. These finite checks test the implementation and exact
identities; they do not replace the general proof drafts.

The default prototype example makes 9 pair-posterior calculations instead of all
15. No later consistency round or progressive merge requests a posterior. This is
a counted example, not a benchmarked runtime or biological-accuracy improvement.
Dense all-pairs arrays are used only in the independent verifier.

## Deliberate boundaries

The target is the unmasked normalized operator. Original support masks and
thresholds, original all-pairs guide-tree construction, the Python HMM and random
generator, bit complexity, complete global-MSA optimization, biological accuracy,
and the prototype's quadratic full-SP aggregation are outside the formally stated
core. The query and arithmetic counts are ordinary mathematical consequences of
the construction, not encoded machine-cost proofs. The paper and metadata state
these boundaries and distinguish the original authors' scope from this partial
answer. Bibliographic novelty remains subject to specialist review.
