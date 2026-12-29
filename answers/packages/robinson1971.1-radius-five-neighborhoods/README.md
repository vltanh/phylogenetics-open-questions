# Exact NNI neighborhoods through radius five

**Overall status: Partial. Bounded-radius mathematical result: Claimed.**

This package addresses `robinson1971.1` (1971), extending exact NNI chance probabilities beyond radius three. It gives, for arbitrary numbers of labelled leaves:

- Exact sphere counts at distances 0–5 from any unrooted binary source tree, in **O(n) arithmetic operations**.
- Exact unconditional chance probabilities for two independent uniform labelled trees, using **19 degree profiles** and no enumeration of the ambient tree space.
- A proof that a pair at NNI distance at most five admits a shortest path preserving every common split.
- Explicit local graph certificates on 4–8 ports, including the exact fourth and fifth sphere data.

The unrestricted radius problem remains open. The radius, ball and exact sphere results for split systems take a three-split small-scaffold condition as a hypothesis. The graph interpretation of compatible splits, cutting and gluing common scaffolds, completeness of the tree insertion procedure, shape orbits and Prüfer enumeration are paper arguments. See [the proof map](PROOF_MAP.md).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Use

```bash
python src/neighborhoods.py --tree examples/caterpillar8.json --radius 5
python src/neighborhoods.py --taxa 8 --radius 5
python checks/verify.py
python checks/static_review.py
```

The first command conditions on a source tree. The second samples both trees independently and uniformly. At eight taxa the latter radius-five probability is exactly `28781/114345`.

The input tree is a JSON undirected adjacency map: all vertices have degree one or three, all names are distinct, and leaf names distinguish taxa. Runtime statements count arithmetic operations on an indexed input; the supplied Python dictionaries add their usual expected hashing costs. Counts and probabilities use exact integers/rationals.

## Contents

- `docs/paper.pdf`, `docs/paper.tex`: mathematical arguments and formal scope.
- `src/neighborhoods.py`: source-tree dynamic program, unconditional formula and CLI.
- `lean/`: pinned Lean/Mathlib project, actual finite core graphs and distance certificates, generic split/walk proofs, **109** synchronized independent Challenge/Solution targets.
- `checks/`: independent binary-tree and NNI-graph constructions, exhaustive local certificates, source-DP and probability checks, offline metadata schema and reproducible archive builder.
- `submission.zip`: standalone Palomar review package, with SHA-256 manifests.

See [RESEARCH.md](RESEARCH.md), [VERIFICATION.md](VERIFICATION.md), and [SUBMISSION.md](SUBMISSION.md). No external Palomar submission or acceptance is claimed.
