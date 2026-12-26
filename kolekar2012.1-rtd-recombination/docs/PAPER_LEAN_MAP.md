# Paper and Lean statement correspondence

The proof library and independent Challenge use the same canonical namespace `RTDMosaic` for all definitions. The public targets are in `RTDMosaicChallenge`. Every public Solution statement is copied from the library statement, with all explicit arguments applied to its proof. The Challenge imports only Mathlib; the Solution imports only the library and never imports the Challenge.

**All entries below are mathematically/source-reviewed, uncompiled proof drafts.** “Target” means an independently stated Palomar obligation, not a successful kernel or Comparator result. The source synchronization script checks the definitions and signatures byte for byte. It does not elaborate Lean.

| Paper claim | Library declaration(s) | Module | Correspondence and boundary |
|---|---|---|---|
| Lemma 2.1 | `window_train_cons`; helper `window_train_simple` | `Windows.lean` | Literal `take`/`drop` decomposition, including truncated final windows. The helper derives the one-transition restriction by induction. |
| Proposition 2.2, `A` row | `histogram_a` | `Histograms.lean` | Actual greedy non-overlapping literal matches, zero multiplicities and residue bridges; empty run lists included. |
| Proposition 2.2, `C` row | `histogram_c` | `Histograms.lean` | Same literal semantics, including final separator and its zero returns. |
| Proposition 2.2, mixed rows | `histogram_ca`, `histogram_ac` | `Histograms.lean` | Positive parts of each mixed word; hypotheses imply all successive occurrences are non-overlapping. |
| Proposition 2.2, remaining words | `histogram_other` | `Histograms.lean` | A nonempty word outside `simpleWord` has no occurrence. Homogeneous words are included in `simpleWord` by allowing a zero-length part. |
| Theorem 3.1 | `short_profile_fibre` | `Fibre.lean` | The exact iff fixes `L`, assumes `K ≥ 2`, and compares full, first-deleted and last-deleted multisets. It covers empty run lists. It makes no assertion that unknown `L` can be recovered. |
| Corollary 3.2 | target `interior_permutation_data`, then library helper `same_data_short_equal` | `Fibre.lean` | The target gives equal three-bag data after any interior permutation; the helper proves equal literal profiles from that data for every admissible bound, including one. The paper's conclusion is their direct composition. |
| Theorem 4.1, arbitrary runs | `arbitrary_bound_mosaic_profiles` | `Fibre.lean` | Literal profile equality for every `K` and every `L,s,t ≥ K`; no pre-assumed histogram correspondence. |
| Theorem 4.1, length and crossover | `family_lengths`, `family_single_crossover` | `Witness.lean` | `s=L=K`, `t=K+1`, length `13K+2`, and the same-coordinate cut `7K+1`. These algebraic identities also hold at zero, although the paper uses positive `K`. |
| Theorem 4.1, novelty | `family_novel` | `Witness.lean` | Requires `1 ≤ K`. It proves unequal literal strings using the differing one-letter windows at `8K+1` and `4K`. |
| Theorem 4.1, complete observations | `family_profiles` | `Witness.lean` | Equality for the finite dependent vector of every word through length `K`. The extra empty-word coordinate is identically empty and has no effect. |
| Corollary 4.2, deterministic | `no_raw_parent_classifier` | `Witness.lean` | The classifier receives both raw DNA parents and the compressed query observation. The labels correspond to the novel/pure strings under `K ≥ 1`. |
| Corollary 4.2, randomized | `family_randomized_error_sum`, `family_worst_error` | `Witness.lean` | Algebraic identity and lower bound for real-valued output. Probability-valued outputs are a special case; restricting them to `[0,1]` is unnecessary for these inequalities. |
| Corollary 4.3 | `equal_histograms_equal_moments` | `Main.lean` | Equality of `(count,sum,sumSquares)` follows by multiset/permutation invariance. Mean, variance, and standard deviation are deterministic functions of this same triple, so their equalities follow by congruence. No independent statistical fact is assumed. |
| Lemma 5.1, suffix threshold | `greedy_filter_lower`, `suffix_boundary_summary` | `Main.lean` | Filtering raw starts below the suffix boundary is exactly restarting the greedy threshold there. This is the changing-phase case, not truncating the full-sequence greedy list. |
| Lemma 5.1, successor/terminal | `suffix_recurrence`, `suffix_terminal` | `Main.lean` | General list identities for the next accepted occurrence and the terminal summary. |
| Lemma 5.1, prefix | `prefix_summary_extend` | `Main.lean` | Appending an accepted occurrence appends exactly one return and adds its moment triple. |

## Definitions and semantic bridge

`Defs.lean` defines DNA as lists over four bases; `literalStarts` filters positions by actual prefix matching; `greedyFrom` accepts the next eligible occurrence; `returnGaps` subtracts the word length between consecutive accepted starts. `returnHistogram` forgets order only after this literal scan. `formulaA`, `formulaC`, `formulaCA`, and `formulaAC` are separate expressions whose equalities to those observations are proved in the draft.

The bridge is explicit: `Windows.lean` classifies literal substrings; `Occurrences.lean` derives the raw start lists; `Greedy.lean` proves greedy progression selection and bridge arithmetic; `Histograms.lean` derives the complete multisets. Neither a run formula nor an observation collision is inserted as a premise of the main theorem.

## Unnumbered explanations and verification limits

The endpoint interpretation of the three-bag condition is elementary multiset subtraction for nonempty lists; the formal main theorem states the three-bag condition directly. No fibre-cardinality theorem is claimed. The implemented scanner's operation counts, the Python program, its floating-point mode, the finite experiments, and the biological interpretation are outside the Lean targets. The source contains a separate concrete `K=5` normalization diagnostic; the unbounded result does not depend on it.

There are 22 public targets. Their intentional Challenge placeholders are excluded from the proof-development admission count. Compilation, kernel checking, axiom-dependency auditing, Comparator, NanoDa, and Palomar acceptance have not occurred. This correspondence document does not claim to substitute for those checks.
