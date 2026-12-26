# Verification record

## Executed

- `python3 checks/verify.py`: 2,300 exact raw-product matrix/threshold cases;
  1,777 cache comparisons with literal original-recursion context unions;
  825 block-equivalence cases; 5,050 reachable interval graphs.
- Deterministic exact interval counts: `(m,k)=(64,16)` gives 294 versus 1,519
  calls. For `(256,32)` the counts are 1,479 and 14,175, for `(1024,64)` they
  are 7,048 and 122,047, and for `(4096,128)` they are 32,521 and 1,012,095.
  Each comparison uses `m >= 2k` and counts interval evaluations.
- Exact example CLI runs produced the same database and per-window results
  with one graph and with root windows grouped into blocks of two.
- Static Challenge/Solution definition, theorem signature and proof-source
  synchronization; no admissions/custom axioms/unsafe shortcuts in canonical
  or Solution sources. Challenge placeholders are intentional.
- All Lake targets built on Lean `v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The public target statements
  retain the original PR signatures.
- The canonical module and all 54 Palomar Solution targets passed
  `#print axioms` checks. Their only dependencies are `propext`,
  `Quot.sound` and `Classical.choice`.
- The sandboxed Comparator accepted all 54 statements, using separately
  exported Challenge and Solution modules and a local configuration with
  `enable_nanoda: false`. The tracked Comparator configuration includes NanoDa.
  The metadata passed the bundled v0.4 JSON schema.
- The updated paper PDF was built with Tectonic. The manifest and submission
  archive were regenerated and their file digests checked.
- Parent mathematical review and an independent research-agent review of
  downward demand computation, composition and finite-spectrum counting.

## Proof scope

The Lean development defines the midpoint descendant graph, context
thresholds and raw recursive calls. It proves correctness for a downward
parent-minimum evaluator and an upward table evaluator on finite words.
Their composition selects exactly the words whose original raw product is
strictly above the root threshold. The finite graph-size bound uses a
ceiling-halving ladder and a finite product cardinality argument.

The paper's numbered mathematical results correspond to these definitions
and targets. The logarithmic rewriting of the halving-ladder length,
operation/bit-cost accounting, Python refinement, reference-count memory
management, parser and sorting implementation are outside formal scope.
The cache-union theorem bounds the total distinct local entries.

## Remaining checks

The local kernel comparison used Lean's default kernel. The package leaves
NanoDa, integration with optimized C++ IPK, biological benchmarks and independent
human review for separate verification. The interval count leaves total
wall-clock time and peak memory dependent on the workload and implementation.
