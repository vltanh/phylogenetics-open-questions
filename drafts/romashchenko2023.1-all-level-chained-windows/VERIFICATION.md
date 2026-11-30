# Verification record

## Executed

- `python3 checks/verify.py`: 2,300 exact raw-product matrix/threshold cases;
  1,777 cache comparisons with literal original-recursion context unions;
  825 block-equivalence cases; 5,050 reachable interval graphs.
- Deterministic exact interval counts: `(m,k)=(64,16)` gives 294 versus 1,519
  calls; `(256,32)` gives 1,479 versus 14,175; `(1024,64)` gives 7,048 versus
  122,047; `(4096,128)` gives 32,521 versus 1,012,095. These are call counts,
  not measured speedups. The comparisons use `m >= 2k`.
- Exact example CLI run with per-window output.
- Static Challenge/Solution definition, theorem signature and proof-source
  synchronization; no admissions/custom axioms/unsafe shortcuts in canonical
  or Solution sources. Challenge placeholders are intentional.
- Relevant Mathlib API names inspected against pinned source commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- All 54 Palomar target signatures and supplied proof sources synchronized;
  `formalization.yaml` validated against the official v0.4 JSON schema.
- Final six-page PDF built twice with `pdflatex`; no build warnings or
  overfull boxes. All six rendered pages visually inspected for legibility,
  clipped equations, table layout and references.
- Parent mathematical review and an independent research-agent review of
  downward demand computation, composition and finite-spectrum counting.

## Proof scope

The formal draft defines an actual midpoint descendant graph, context
thresholds and raw recursive calls, not a free oracle. It proves a downward
parent-minimum evaluator and then an upward table evaluator on finite words.
Their composition selects exactly the words whose original raw product is
strictly above the root threshold. The finite graph-size bound uses a
ceiling-halving ladder and a finite product cardinality argument.

The paper's numbered mathematical results correspond to these definitions
and targets. The logarithmic rewriting of the halving-ladder length,
operation/bit-cost accounting, Python refinement, reference-count memory
management, parser and sorting implementation are outside formal scope.
The cache-union theorem bounds total distinct local entries, not peak memory.

## Not executed or established

Lean compilation/elaboration, kernel checking, runtime axiom dependency
inspection, Comparator, NanoDa, integration with optimized C++ IPK, biological
benchmarks, universal wall-time or memory improvements, and independent human
review. Proof-source review can miss elaboration errors. The package is a
reviewable research/formalization draft.
