# Proof coverage and verification record

**Status: agent-reviewed draft; no Lean compilation.** The proof-development files and Solution contain no admitted proofs. The 26 deliberate placeholders in Challenge are independent problem statements. No successful Lean build, kernel axiom audit, Comparator run, or Palomar acceptance is claimed. The supplied proof scripts may still contain elaboration errors.

## Exact model boundary

The input is a fixed, ordered alignment and fixed model parameters. Latent histories are nonempty finite lists of nonnegative block lengths whose sum is the observed length. Their count has law `Pr(Z=z)=ρ(1−ρ)^(z−1)` for `z≥1`, with `0<ρ≤1`. Category labels are independent and identically distributed across blocks. An empty block has the same mixture mass `e` at every position, with `0≤e≤1`.

The Lean array `b i h` is the paper's `B(i,i+h)`: starting position and block length, rather than two endpoints. The analytic identities use real weights. Probability interpretations additionally require the input block probabilities to come from a nonnegative normalized block law. The PIP stochastic construction and pruning formulas are supplied from the cited papers; they are not axioms or reconstructed stochastic-process definitions in this Lean project.

Posterior statements apply only to positive-likelihood observations. The conditional gap law additionally requires a composition with positive posterior mass. The Lean cancellation lemma uses the corresponding nonzero scalar hypothesis. This matters at `ρ=1`, when compositions with multiple positive blocks have posterior mass zero. All formulas avoid division by `1−ρ`.

## Statement map

All names below have namespace `GeoPIPMarginal` in the proof development and `GeoPIPMarginalChallenge` in the independent Challenge and Solution. The Challenge repeats the definitions without importing the proof library. The generated Solution repeats the same definitions and states the same signatures, then invokes the corresponding library theorem. Static synchronization checks are distinct from Lean checking.

| Paper statement | Lean targets | What is represented |
|---|---|---|
| Lemma 1, independent categories | `mixture_factorization`, `mixture_empty_bounds` | Finite sum over all category assignments equals a product of sums; probability-mixture empty mass lies in `[0,1]`. |
| Lemma 2, canonical histories | `decode_encode`, `encode_decode`, `raw_history_has_canonical`, `raw_history_unique_composition`, `canonical_runs_injective`, `canonical_sum` | Actual weak-composition lists are encoded by a positive composition and zero runs, with inverse laws, fixed-length existence, composition uniqueness, gap uniqueness, and preserved total length. Auxiliary `decode_length` and `codeOf_emptyCount` give total latent length. |
| Theorem 3, exact marginal | `hasSum_rawWeight`, `marginal_empty`, `marginal_nonempty` | Literal infinite sums of decoded raw-history weights, including the zero-column `Z≥1` convention; a finite positive-composition sum for nonempty data. `HasSum` over real weights gives summability. |
| Theorem 4, dynamic program | `visibleSum_zero`, `visibleSum_succ`, `recurrence_unique`, `marginal_dp` | Base case, first-part partition recurrence, uniqueness by strong induction, and root extraction with factor `ρ C²`. Recurrence claims allow arbitrary real block arrays and real transition weight. |
| Proposition 5, conditional zero runs | `conditional_gaplaw`, `hasSum_gapPosterior`, `hasSum_gapCount` | Cancellation of a nonzero composition weight, normalization of the product geometric law, and expected empty-block count `(k+1)s/(1−s)`. |
| Proposition 5, visible and total means | `visibleMoment_zero`, `visibleMoment_succ`, `visible_first_moment_dp`, `normalized_weights_sum`, `posterior_mean_ratio`, `total_blocks_mean` | Visible-count recurrence, explicit unweighted-first-block root identity, finite posterior normalization and mean ratio, and the algebraic averaging step for total count. |
| Proposition 5, empty observation | `hasSum_empty_posterior_count` | The mean of the correctly normalized law on `Z=u+1`, equal to `C`; likelihood normalization is supplied by `marginal_empty`. |
| Corollary 6, one-block boundary | `rho_one_nonempty`, and `marginal_empty` specialized to `ρ=1` | The nonempty marginal equals one whole-block probability; the empty marginal equals `e`. |

The finite posterior is the normalized finite weight sum defined by the marginal formula, so the generic finite normalization and mean lemmas are instantiated with those weights. No abstract conditional-probability measure or probability monad is used. The concrete history codec and its fixed-length theorems supply the connection from the source's actual segmentation lists to the canonical sum; the sum is not merely asserted to represent them.

The operation count, floating-point implementation, PIP pruning interface, and optional Python boundary/segment diagnostics are outside the Lean claims. The paper labels those boundaries explicitly. The algorithm uses arbitrary numbers of columns and categories, and accepts block weights from arbitrary fixed trees through its stated interface; it does not infer an alignment or tree.

## Checks actually run

Run from this question directory:

```sh
python3 lean/scripts/package_sources.py --check
python3 checks/verify.py
python3 src/geopip_marginal.py src/example.json
```

The source synchronizer reported **26 targets** with matching copied definitions and signatures and no proof-development holes. Its lexical no-hole check is not a kernel proof. The Comparator configuration names these targets and permits only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`; this is a policy for a future run, not an observed axiom dependency report.

The independent Python checks recorded in [checks/results.json](checks/results.json) passed:

| Check | Cases | Independent comparison |
|---|---:|---|
| Raw-history codec | 5,461 | Encode and decode lists, including zeros, in both directions. |
| Exact finite likelihood and count moments | 63 | Complete enumeration of all positive compositions against the dynamic program; includes `ρ=1`, zero weights, `e=0`, and `e=1`. |
| Raw infinite-series prefixes | 248 | Enumerate all raw weak compositions for normalized block-law fixtures; check monotonicity and error bounded by the geometric tail `q^M`. |
| Published PIP block formula | 21 | Evaluate block masses directly and enumerate positive compositions, comparing with log-space likelihood and means. |
| Optional segment posteriors | 756 | Compare each reported segment probability against complete finite enumeration. |

The PIP example gives log-likelihood `−8.524472965317475`, expected visible-block count `1.449767254990573`, and expected total count `1.669619085370333`. Exact-rational checks validate finite algebra on the tested inputs. They do not establish universal correctness, machine floating-point error bounds, or biological-data performance.

## Review and remaining gates

The authoring agent reviewed the proof scripts and consulted the pinned Mathlib source APIs. Two other agents checked the model, geometric elimination, actual-history representation, boundary cases, and paper-to-Lean coverage. A separate review identified and resolved the zero-posterior conditioning issue, added direct empty-count and root first-moment targets, and corrected manuscript notation. No human line-by-line review is claimed.

Later machine verification can run the commands in [README.md](README.md). `lean/scripts/Audit.lean` is supplied to print the actual theorem axiom dependencies; it has not been executed. Metadata intentionally omits the unmeasured `status.axioms` field. Palomar submission and acceptance remain separate from preparation of these files.
