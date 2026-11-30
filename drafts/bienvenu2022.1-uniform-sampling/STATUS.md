# Status

- **Question:** `bienvenu2022.1` — exact enumeration and uniform sampling of unranked tree-child networks.
- **Mathematical result:** **Claimed**, as a constructive completion using the already-published counting recurrence and constant-fibre code bijection.
- **Novelty boundary:** the existence of a sampler is an implication of published ingredients. The deliverable is an explicit polynomial algorithm, rank/unrank implementation, direct decoder, corrected variable-reticulation law, and reproducible checks. No new counting formula or new structural encoding is claimed.
- **Lean:** Partial formal coverage, source-reviewed draft; no compilation, elaboration, kernel or comparator run. Mathematical foundations and unformalized implementation bridges are named in `PROOF_SCOPE.md`.
- **Original class:** all leaf-labelled, unranked binary tree-child networks for every `n` and `k`; the package also handles all `d >= 2`, fixed or varying `k`, and nonnegative rational reticulation activities.

## Established

1. An exact positive recurrence table with prefix sums and arbitrary integer counts.
2. Deterministic word rank and unrank, including boundary cases.
3. Actual graph decoding and its inverse with continuation choices.
4. Exact `2^(n-k-1)` code fibres and uniform pushforward.
5. Uniform sampling over all reticulation counts using the necessary `2^k` correction.
6. `O(n²(k+1))` preprocessing and `O(n²)` per sample for each fixed `d` in the arithmetic model.

## Remaining work

- Compile and kernel-check the Lean draft; formalize the full graph-code correspondence and program refinement if complete formal certification is required.
- Independent specialist review of source interpretation and priority.
- Improve memory for large `n` (the full all-`k` table has cubic many integer cells).
- Sampling with extra topology constraints, such as normality or a specified displayed tree, is not part of the original unconditioned sampling result and is not claimed here.

The research track is complete at the stated algorithmic scope; it is not a new asymptotic-enumeration result.
