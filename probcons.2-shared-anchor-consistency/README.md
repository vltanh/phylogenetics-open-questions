# Shared anchors for probabilistic consistency

**Result status: Partial.** See [STATUS.md](STATUS.md) for the established result, unresolved part of the original question, and decision to move on.

Question **`probcons.2` (2005)** asks how to avoid the initial quadratic collection
of pairwise posterior matrices. This package gives an approximation scheme for
the **unmasked, normalized ProbCons consistency transform, with identity
self-blocks reset on every round**.

The [paper](docs/paper.pdf) develops an arbitrary-size result:

- Sampling `k` shared sequence anchors uses at most `n k` pair-posterior requests.
  Every transformed residue-pair entry is controlled simultaneously by a
  Hoeffding bound.
- Match marginals are doubly substochastic. That gives a length-independent
  factor-two stability bound per round and an explicit repeated-round guarantee.
- A block-diagonal plus low-rank recurrence performs later rounds exactly on the
  sampled kernel, without further posterior requests or all-pairs materialization.
- Aggregated features provide profile-column scores. Entrywise error gives score
  regret and screening guarantees for exact optimization over a specified
  candidate family, including ties.

The feature width is the **sum of sampled sequence lengths**, and it can double
each round. The posterior-query saving is separate from total runtime, factor
storage, and the cost of producing a dense output.

## Run the exact-rational prototype

```sh
python3 checks/anchor_consistency.py
```

The default six-sequence example uses two prescribed anchors and makes **9 pair
calculations versus 15** for all pairs. Its second round and progressive profile
merges make no additional pair requests. The demonstration uses an explicitly
specified symmetric pair-HMM; it does not reproduce the original ProbCons
parameters.

To sample anchors, provide a JSON input with `sequences`, `samples`, `seed` and
`rounds`, for example:

```json
{
  "sequences": ["ABA", "AAB", "BA", "ABB", "BAB", "AA"],
  "samples": 2,
  "seed": 17,
  "rounds": 2,
  "failure_probability": 0.05
}
```

```sh
python3 checks/anchor_consistency.py input.json
```

An explicit `anchors` list selects deterministic anchors instead. The program
does not attach the random-sampling confidence guarantee to that mode. A supplied
`guide_tree` is optional; otherwise it uses a balanced tree from input order.

## Scope

The original implementation applies support masks and numerical thresholds after
relaxation. Those operations are outside this factorization theorem. The supplied
guide tree also avoids assuming an uncomputed all-pairs guide tree. The
progressive output is a heuristic, so the fixed-family score guarantee is not a
claim of globally optimal MSA.

FSA already used selected sequence pairs, QuickProbs 2 used selective consistency,
and randomized matrix multiplication and Hoeffding bounds are established
methods. The claimed contribution is the source-specific combination and its
explicit guarantees. [RESEARCH.md](RESEARCH.md) records the primary-source audit
and remaining scope; bibliographic priority needs specialist review.

## Reproduce the checks

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py --check
```

The recorded [verification report](checks/verification.json) contains **8,988
passed exact-arithmetic assertions**. These include literal HMM paths versus
forward–backward marginals, 159 compact-versus-dense round comparisons, gap
constraints, profile scores, tied optimizers, and oracle completions. Dense
all-pairs arrays occur in the independent verifier, not the sampled prototype.
The [proof review](docs/PROOF_REVIEW.md) and [literature audit](docs/LITERATURE.md)
separate mathematical review, computational checks and remaining scope.

## Lean and Palomar status

The Lean proof drafts are source-reviewed and **uncompiled**. They model finite
pair-alignment marginals, identity-reset consistency, bounded shared sampling,
matrix recurrences and finite alignment scores. They do not assume the desired
probability bound as a premise. Python code and runtime counts are checked
separately.

The package follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout:
the paper and its LaTeX source, a pinned Lean project, independent Palomar
Challenge and Solution files, metadata, comparator configuration, executable
checks and a reproducible submission archive.

No Lean elaboration, kernel run, Comparator/NanoDa run or external submission is
claimed. The package is prepared for submission and review.

## Credit

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the draft,
prototype and proposed formalization. Human mathematical review and empirical
biological evaluation remain outstanding.
