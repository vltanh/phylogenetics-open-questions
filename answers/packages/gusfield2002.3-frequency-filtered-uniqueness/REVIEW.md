# Manual review and verification record

Review date: **2026-11-29**. This is a research draft. **Lean compilation, a kernel axiom audit, and Comparator execution were not run.**

## Mathematical and source review

The authoring agent and two independent agents reviewed the chain from compatible binary matrices to the finite uniqueness estimate. The review checked:

- Compatibility is the actual binary four-gamete predicate. The equivalence with a perfect phylogeny is a cited classical theorem, not an assumed uniqueness conclusion.
- Complement closure is essential to the minimal-shore disjointness argument. Every shore contains a minimal shore, giving a sufficient homozygote certificate with at most `floor(2n/s)` witnesses.
- Unique phase means each individual's unordered pair of complete haplotypes. The proof compares every compatible resolution with the same genotypes and allows independent swaps of the two homologues.
- Randomness is a uniform permutation of distinguishable chromosome copies. The exact no-hit probability is derived from equal permutation fibers and an explicit count of injections; no independence of sites or witnesses is assumed.
- The exponential inequality includes the zero-probability case `s > n`. The unfiltered private-mutation result is deterministic and is not used to claim a probabilistic coalescent counterexample.

The source audit checks the original question, the current Chung–Gusfield author manuscript's 5% allele-frequency restriction, and prior uniqueness and reconstruction results. The both-homozygotes criterion is credited to Bafna et al. The hypotheses differ from a lower bound on the frequency of every complete haplotype. See [source-audit.md](docs/source-audit.md) for precise sources and remaining scope.

## Checks actually run

| Check | Observed result |
| --- | --- |
| Independent finite checker | Passed: 4,017 compatible matrices, 17,881 matrix–matching instances, 49 matching-probability identities, and 230 private-mutation relocations |
| Competing phasings | All compatible unordered resolutions enumerated for the tested dimensions |
| Shared-definition synchronization | Definitions in the independent Challenge match the library |
| Challenge/Solution statement audit | All 12 target signatures agree |
| Proof-source audit | No `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` in library/Solution; Challenge holes are intentional |
| Submission metadata | `formalization.yaml` passes schema v0.4 validation; Comparator enables Nanoda and permits only the intended standard axioms |
| Dependency pins | Lean/Mathlib `v4.37.0-rc1`; Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Manuscript | Two LaTeX passes; all six rendered pages visually reviewed, with readable tables and no clipping |

The exact finite checker and source/statement audits are reproducible with the commands in [README.md](README.md). They support the proposed mathematics and alignment but do not establish Lean elaboration or kernel acceptance. The manuscript contains the full mathematical arguments; the Lean files contain matching proof-term drafts. No Palomar submission or acceptance is claimed.
