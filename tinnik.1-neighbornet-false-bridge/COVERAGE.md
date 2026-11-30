# Paper, definitions and proof scope

**Catalogue question: Partial. Scoped counterexample theorem: Claimed.** These labels concern the reach of the research result; the Lean status remains source-reviewed and uncompiled.

All 34 Palomar target statements are copied exactly from the corresponding library declaration headers. The Challenge imports only Mathlib and contains a byte-for-byte copy of `Defs.lean` after its import. It imports no solution theorem. The generated Solution proves the same interfaces from the library. `checks/audit_sources.py` checks those source-level properties; it does not run Lean.

| Manuscript claim | Lean targets | Definitions being checked |
|---|---|---|
| Theorem 1: actual binary timed network | `binary_degrees`, `clock_positive`, `positive_parameters`, `inheritance_normalized`, `graph_connected` | Complete arc list, ages, backward parent choices, edge survivals |
| Theorem 1: level-3 core and true tree of blobs | `bridge_certificate`, `core_certificate` | Literal edge deletion and graph reachability, not an assumed split list |
| Theorem 1: displayed quartet supports | `switching_paths`, `displayed_table`, `switching_four_point` | All eight full parent switchings, ancestor paths and literal tree distances |
| Theorem 1: coalescent laws | `coalescent_table`, `cf_probability` | Four unresolved labelled lineages, independent hybrid routing and exact first-merger edge kernel |
| Theorem 1: no quartet anomalies | `cut_rows`, `blob_minimum_gap`, `no_quartet_anomalies` | Exact rational CF table and displayed support computed above |
| Theorem 2: original categorical NANUQ distance | `population_distance` | Scores from the actual quartet classes, summed over literal containing quartets |
| Theorem 2: specified ordering | `selection_trace`, `cluster_transition_trace`, `expansion_trace`, `canonical_order` | Every cluster and endpoint minimization, tie rule, fresh label and expansion |
| Theorem 2: split design matrix | `design_entries` | Interval sides for the returned order, pair-separation indicator |
| Theorem 2: real NNLS fit | `projection_certificate`, `projection_value_real`, `inverse_roundtrip`, `objective_gap`, `projection_optimal`, `projection_unique` | Exact rational certificate plus real sum-of-squares identity and real left inverse |
| Theorem 2: incompatible true/fitted bridge sets | `projection_bridges`, `finite_failure` | Compatibility among **all positive** fitted splits and the independently computed graph bridges |
| Theorem 2: noncircularity | `noncircular_certificate` | Kalmanson inequalities for every permutation of the six taxa |
| Proposition 3: decision robustness | `cut_majority_gap`, `minimum_stable`, `decisions_stable` | Arbitrary real perturbations of size less than `1/128`, with structural equality for the six tree-like rows |
| Section 5: observable conflict | `input_conflict` | Actual B-quartet `acde` crosses the false split two against two; the finite guard leaves only the true bridge |

## Explicit interpretation boundaries

1. **Continuous coalescent semantics.** The standard Kingman edge identity is `P(no merger of k lineages)=exp(-binom(k,2)·ell)`, with a uniform first pair. The manuscript proves that incomparable edge events commute for the unrooted four-lineage observable: if both groups can merge, they are complementary pairs and identify the same split. The formal object is this explicit finite kernel. A full continuous-time coalescent process is not constructed in Lean and no process-equivalence axiom is inserted.
2. **Splits-graph realization.** The exact finite theorem establishes the positive support and its globally compatible internal splits. Their interpretation as bridges in a frontier-minimal circular splits graph uses [NANUQ (2019), Proposition 30](https://doi.org/10.1186/s13015-019-0159-2), a credited background theorem, not an added axiom.
3. **Noncircularity.** Lean checks all literal permutations fail the Kalmanson conditions. Their standard characterization of circular metrics is background from [Bryant–Moulton–Spillner (2007)](https://doi.org/10.1186/1748-7188-2-8).
4. **Open parameter neighborhood.** Lean proves the explicit coordinate stability statement. The paper then uses continuity of the finite polynomial kernel, the structural `a,b` exchangeability, and strict anomaly inequalities to obtain a neighborhood within the fixed network model. Those general topological consequences are not separate Lean targets.
5. **Statistical interpretation.** With independent loci and a quartet classifier converging to the population decisions, a finite union bound transfers the population failure to asymptotic failure. The result does not assert convergence for all fixed-significance tests. Probability theory for an entire sampling experiment is not implemented.
6. **Tie enumeration.** The deterministic 2007 trace is in Lean. The exhaustive four-order result is an additional exact Python computation with rational certificates for all four fits. It is not represented as a Lean exhaustive-search theorem and is not a probability statement.
7. **Current software.** The package implements a precisely specified mathematical variant of the 2007 recurrence. It makes no assertion that current SplitsTree, phangorn, or the revised 2023 recurrence uses these ties or returns this order.

These are boundaries of the implementation, not gaps hidden behind unproved solution axioms. No solution admission, custom axiom, opaque theorem surrogate, or native-evaluation proof escape occurs. All Lean proof claims remain **source-reviewed drafts, not compiled or kernel-verified results**.
