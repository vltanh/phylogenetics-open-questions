# Common lower bounds in the Tuffley poset

This directory addresses **`moulton2004.2`**, the question on p. 720 of
Moulton and Steel, [*Peeling phylogenetic 'oranges'* (2004)](https://doi.org/10.1016/j.aam.2004.03.003):
characterize when an arbitrary collection of semilabelled forests has a common
lower bound in the Tuffley poset.

## Result

There is a polynomial-time forced-merger test, with no bound on the number of
taxa or input forests.

1. Start with singleton blocks.
2. Merge two blocks if they lie in the same component of an input forest but no
   edge of that forest separates the **entire** blocks.
3. Repeat until no such pair remains. If a merged block crosses components of
   any input forest, reject.

**A common lower bound exists exactly when this test accepts.** On acceptance,
one vertex labelled by each final block is a common lower forest. On rejection,
the merge trace and a pair forced across different source components form an
obstruction certificate.

The proof also establishes:

- At most `|X|²` simultaneous rounds suffice.
- Every terminating order of forced merges produces the same partition.
- The output partition refines the component partition of every common lower
  bound. This does not assert that the Tuffley poset has a greatest lower bound.
- Internal labels, multiple labels at one vertex, disconnected forests, empty
  input, and the empty taxon set are included.

The mathematical theorem even allows an arbitrary index type for the family;
the polynomial-time interpretation assumes finite, explicitly listed input.

## Paper and exact formal scope

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/Tuffley/Defs.lean): compatible split systems, the original
  three-part order, and the closure algorithm.
- [Closure proof](lean/Tuffley/Closure.lean).
- [Main theorems](lean/Tuffley/Main.lean).

The paper and Lean use the same split-system definition of a semilabelled
forest and the same order (Moulton--Steel's (O1), (O2)(i), (O2)(ii)). The known
equivalence between compatible split systems and graph trees is cited, not
re-proved in Lean. The existence of a common lower bound is **not** assumed.
Every numbered new paper result is proved by its stated argument in Lean.

```lean
theorem common_lower_bound_iff :
    HasCommonLowerBound F ↔ ∀ i, closure F ≤ (F i).component
```

The source has no project axioms or proof placeholders. The intentional holes
in the independent Palomar Challenge are excluded from the solution audit.
The Python implementation and its operation count are not a verified code
extraction; Lean verifies the mathematical algorithm and its finite bound.

## Run the algorithm

`checks/solver.py` accepts component partitions and all edge splits in JSON.
Both orientations need not be entered. It validates the split axioms and
returns either a partition or a replayable obstruction.

```sh
python checks/solver.py checks/example.json
python checks/verify.py
```

The independent checker enumerates every semilabelled forest in split
coordinates on up to four taxa. The forest counts are `1, 3, 15, 121`.
It checks all ordered pairs at those sizes and all ordered triples on three
taxa: **18,251 families**, plus empty cases. For each family, an independent
oracle enumerates every candidate rank-zero lower partition. The checker also
replays certificates and reverses input and merge order. All checks pass.

## Reproduce the proof and paper

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/Tuffley/comparator.json
cd ../docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`, with the dependency manifest
committed. The strict axiom audit examines all local declarations and permits
only `propext`, `Classical.choice`, and `Quot.sound`. The comparator requires
its own installed runner and sandbox support; its configuration is included.
Actual local and comparator results are recorded in `checks/verification.txt`.

## Palomar submission

Use project path `moulton2004.2-tuffley-lower-bounds/lean` and the files in
[lean/palomar/Tuffley](lean/palomar/Tuffley/): independent `Challenge.lean`,
proved `Solution.lean`, `comparator.json`, and `formalization.yaml`.
The synchronization check compares copied definitions literally and compares
each Challenge statement with the corresponding Solution statement. No
Palomar submission or source-author endorsement is claimed.

## Remaining questions and provenance

This draft claims the general lower-bound existence characterization. It does
not compute every maximal common lower bound, the entire common lower ideal,
or the Möbius function; those are separate questions.

The proof, implementation, and paper were prepared by OpenAI Codex under
The-Anh Vu-Le's direction. The literature review covers the original question,
the regular decomposition, interval shellability, and the later nonshellability
result. No human has reviewed the new proof line by line. The claimed novelty
and the correspondence with the intended geometric application remain subject
to independent mathematical review.

License: [Apache-2.0](../../docs/LICENSE).
