# Sparse-CFN sequence length and a maximum-compatibility certificate

**Partial — question `erdos1999-part1.1`.** The original general upper-bound
question is not claimed solved. This directory gives a sharp-order upper bound
for every binary tree shape with an arbitrary number of taxa in a specified
sparse CFN regime, together with a practical certificate for the unique global
maximum-compatibility (MC) optimum.

For fixed `0 < α ≤ β`, suppose every edge mutation probability lies in
`[α/n, β/n]`. Then `O(n log n)` sites suffice for unique MC recovery uniformly
over all binary `n`-taxon trees. The existing `Ω(n log n)` MC lower bound matches
the order. The result uses Steel's published CFN pattern bounds; those bounds
are credited, not presented as new. General CFN parameters include inconsistent
instances, so an unconditional model-uniform finite upper bound is impossible.

## Main finite result

For any finite categorical distribution, let `G` be good categories with mass
at least `x`, and `B` bad categories whose individual masses are at most `y`.
With `k = 3ℓ` iid samples,

```text
Pr[some good category has count < 3, or some bad category has count ≥ 3]
    ≤ 3 |G| (1 − x)^ℓ + C(3ℓ,3) y².
```

There is no factor depending on `|B|`. The bad event is bounded by collisions
on sample triples: `Σ_bad p(s)³ ≤ y² Σ_bad p(s) ≤ y²`. This is useful for
binary splits because there are exponentially many possible false splits.

For sparse CFN, take `a = α exp(−4β)`, `b = 16β²`, `x = a/n`, and `y = b/n²`.
Provided `n ≥ max(4, 2β, 12β²/α)`, the choice

```text
ℓ = ceil(3 n log(n) / a),       k = 3ℓ
```

has failure probability at most `3/n² + C(k,3)b²/n⁴ = O(log³ n/n)`.
The constants are conservative; no practical sample-size optimality is claimed.

## An exact certifier that may abstain

Count observed nontrivial binary splits. Select the `n−3` largest counts.
If these splits are compatible and their minimum count strictly exceeds every
excluded count, output their tree and the count gap. Otherwise return
`uncertified`.

Acceptance proves global MC optimality on **every input**, regardless of the
generating model. A competing binary tree must replace equally many selected
splits by strictly less frequent ones. On the sparse-CFN success event, the
selected splits are exactly the true splits. The reference implementation is
in [`src/certify_mc.py`](src/certify_mc.py). Its input is JSON containing equal
length binary sequences; its output is a certificate and Newick tree or an
explicit abstention. Uncertified does not mean that no optimum exists.

```sh
python src/certify_mc.py input.json
python checks/verify.py
```

## Paper and formalization

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex): complete
  mathematical argument and its CFN specialization.
- [`SOURCE_QUESTION.json`](SOURCE_QUESTION.json): exact catalogue row before changes.
- [`LITERATURE.md`](LITERATURE.md): repository and primary-literature audit.
- [`ALIGNMENT.md`](ALIGNMENT.md): exact paper–Lean correspondence and boundaries.
- [`lean/`](lean/): pinned Lean `v4.37.0-rc1`, Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the requested reference.
- [`lean/palomar/SparseCompatibility/`](lean/palomar/SparseCompatibility/):
  independent Mathlib-only Challenge, separate Solution, comparator configuration,
  and formalization metadata.
- [`palomar-submission.tar.gz`](palomar-submission.tar.gz): source submission bundle.

The Lean draft proves the finite iid probability calculation itself: product
weights, cylinder events, the three-block argument, and the triple-collision
union bound. It does **not** assume the advertised concentration result as an
axiom. It also proves the strict-frequency finite-set inequality and explicit
sparse-category bound.

**Verification status:** mathematical and source-API review, not kernel
verification. Lean compilation and the Palomar comparator were not run, as
permitted by the request. No `sorry`, custom axiom, `admit`, or unsafe shortcut
occurs in proof modules or Solution. Four `sorry`s appear only in the deliberate
Challenge placeholders. The cited CFN pattern theorem, standard split-to-tree
representation, inherited lower bound, and asymptotic interpretation are
explicit background/application boundaries, not hidden Lean assumptions.

## Checks completed

The standard-library checks compare accepted outputs to exhaustive global MC
optimization over all binary trees on 4–7 taxa: 3, 15, 105, and 945 trees,
respectively. All 552 certificates accepted among 850 input histograms were
the unique global optima. Additional exact rational enumeration checked three
small iid laws and all 512 edge-flip assignments of one six-leaf CFN example.
See [`checks/results.json`](checks/results.json). These checks are supplementary
and do not replace the unrestricted proof.

## Remaining work

The unrestricted upper-bound question remains Partial. This work does not cover
all consistent CFN parameters, fixed positive lower edge probabilities, or
multistate MC. Exact leading constants and confidence-optimal finite bounds
remain open. The certifier does not solve worst-case MC instances efficiently.

The draft has not received independent human review. The-Anh Vu-Le directed the
work; OpenAI Codex produced the research argument, implementation, Lean draft,
and packaging. No journal or Palomar submission has been made.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/check_alignment.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SparseCompatibility/comparator.json
```

The final four commands are instructions for future kernel/comparator checking,
not commands claimed to have run in this session.

License: Apache-2.0, following the parent repository.
