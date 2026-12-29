# Equal-input degeneracy and a GTR counterexample for joint alignment likelihood

**Question:** `sate-ii.1` (Liu et al., 2012). **Result: negative answer for ordinary homogeneous GTR.**

For the four unaligned sequences **AC, AC, GT, GT**, every alignment and every GTR parameter choice on the quartet split **13|24** has likelihood at most

\[
15/1024=0.0146484375.
\]

On **12|34**, one explicit K2P generator and an ungapped alignment attain a likelihood at least

\[
(253/2048)^2(255/256)^8\approx0.0147905001>15/1024.
\]

All off-diagonal rates and all five edge lengths of the witness are strictly positive and finite. Thus a feasible candidate on one topology beats **every** alignment and parameter choice on the other. This refutes the proposed equality of optimized likelihoods; no assumption that a maximum exists is needed.

The same directory retains the previously verified positive result for the finite-state equal-input family, including F81 with unequal stationary frequencies: state splitting preserves every ungapped row and dominates the original alignment on every topology at zero edge lengths.

## Exact GTR model and witness

States are ordered A, C, G, T. The upper bound allows every positive stationary vector, every reversible rate matrix with nonnegative off-diagonal entries and zero row sums, and every nonnegative branch-length vector. The same generator and stationary vector are used on all edges and sites. Gaps are missing observations. Alignments are literal finite column lists with the prescribed ungapped rows; their lengths are unrestricted, and all-gap columns are explicitly removed without changing scores.

The matching-topology witness uses uniform frequencies and

\[
Q_* = \begin{pmatrix}
-1027&1&1025&1\\
1&-1027&1&1025\\
1025&1&-1027&1\\
1&1025&1&-1027
\end{pmatrix}.
\]

Its internal length is `1/256`; each pendant length is `1/(256*2052)`. The two columns are `A,A,G,G` and `C,C,T,T`.

The formalization starts with the ordinary matrix exponential `exp(t • Q)`. It proves stochasticity, reversibility, and the common semigroup law, then derives the bound. The explicit K2P exponential is obtained by a verified Hadamard diagonalization. The feasible lower bound retains nonnegative terms in the actual pruning sums.

## Why all alignments are covered

1. Reversibility and the half-time semigroup identity imply the pair bound `π(a) P_t(a,b) ≤ π(a)π(b)/(π(a)+π(b))` for distinct states.
2. Projecting any alignment onto the representative rows AC and GT gives one of thirteen ordinary pair-alignment types. Twelve have score at most `1/108`. The remaining trace is the two paired columns AG and CT, with projected bound at most `1/64`.
3. A frequency at most `1/16` sharpens that bound to `15/1024`. Otherwise all frequencies lie between `1/16` and `13/16`. An extra full column contributes a factor at most `13/16`; without an extra column, the two full wrong-tree patterns each contribute a conditional-cherry factor at most `13/14`.
4. The finite witness exceeds the resulting universal upper bound by exact rational inequalities.

Liu et al.'s Appendix already contains a K2P single-column topology preference with fixed uniform frequencies. The new result controls **all alignments and all fitted GTR frequencies and rates** using two complementary sites. It does not claim a GTR rate-mixture extension. The source search found no later resolution but does not establish exhaustive priority.

## Retained equal-input result

For every alignment `A`, valid equal-input tree `T`, and target topology `U` covering the same taxa,

```text
likelihood(A,T) ≤ likelihood(trim(split(A)),zero(U)).
```

Both splitting and trimming preserve every ungapped input row. Trimming also preserves the exact score and removes all-gap columns. Complete optimization upper-bound sets are equal on all topologies, including when stationary frequencies are fitted within any common family. A separate column theorem covers arbitrary finite mixtures sharing a stationary vector. The copy-or-reset expansion is proved from the actual pruning recursion.

This equal-input theorem uses the closed retention interval `[0,1]`, so its dominating tree has zero-length edges. A continuity theorem for strictly positive equal-input lengths, continuous mixtures, and weighted-common-supersequence algorithms is outside this package. The GTR counterexample itself has strictly positive edges.

## Code and paper

- [Draft paper source](docs/paper.tex) and generated `docs/paper.pdf`.
- `lean/F81Alignment/GTRRaw.lean`: principal theorems stated directly with matrix-exponential pruning.
- `GTRGenerator.lean`, `GTRSemigroup.lean`: actual rate-matrix bridge and pair bound.
- `GTRQuartet.lean`, `GTRProjection.lean`, `GTRAlignments.lean`: pruning, all thirteen projected alignment types, and universal upper bound.
- `GTRK2P.lean`, `GTRLower.lean`, `GTRSeparation.lean`: explicit finite witness and strict separation.
- `Defs.lean`, `Mixture.lean`, `Clusters.lean`, `Expansion.lean`, `Splitting.lean`, `Main.lean`: retained equal-input proofs.
- `lean/palomar/F81Alignment/`: independently copied primitive definitions, Challenge, Solution, comparator, and metadata.

| Manuscript claim | Lean declaration |
|---|---|
| Theorem 7: GTR negative answer, all parameters and alignments | `GTRAlignment.raw_optimization_bounds_differ` |
| Lemma 8: GTR pair bound | `GTRAlignment.raw_pair_bound` |
| Lemma 9: universal wrong-topology upper bound | `GTRAlignment.raw_wrong_quartet_bound` |
| Lemma 10: finite feasible witness score | `GTRAlignment.raw_witness_score_lower` |
| Theorem 1: equal-input domination and row preservation | `F81Alignment.trimmed_universal_domination` |
| Theorem 5: optimization bounds with fitted frequencies and no-all-gap convention | `F81Alignment.profiled_bounds_iff`, `F81Alignment.bounds_iff_no_allgap` |
| Theorem 6: explicit finite-weight column mixtures | `F81Alignment.finite_weighted_mixture_bound` |

## Verification

The full GTR and equal-input libraries, Challenge, and Solution passed verification on November 29, 2026: [run 46282605264, job 141407960011](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282605264/job/141407960011), commit `ebda21d93f760e8035ce912092a9eb0a1b522c13`. Comparator accepted all **11 theorem targets**, including exact agreement with the independently copied Challenge. All **30 audited declarations** use only `propext`, `Classical.choice`, and `Quot.sound`. **Lean default, Nanoda, and Con-Ron** each accepted the proof package. The workflow retains the axiom audit and comparator report as its verification artifact.

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py
lake env lake comparator --config=palomar/F81Alignment/comparator.json
```

Only the Challenge contains intentional `sorry` placeholders. No proof source uses `sorry`, `admit`, `native_decide`, or a declared axiom. The Challenge imports no GTR proof module: its primitive rate-matrix, alignment, witness, and raw-pruning definitions are copied independently. The synchronization checker detects drift. The concrete witness in the Challenge is pure matrix and numerical data; the theorem proves its positive frequencies, normalization, positive rates, zero row sums, symmetry, and positive lengths. The full model-level theorem depends on the verified generator bridge and finite witness, not on assumed semigroup or probability bounds.

## Palomar source package

The verified package is ready for submission; this work has not submitted it to Palomar. From the original monorepo root, create the isolated source snapshot:

```sh
python .github/scripts/export_alignment_package.py \
  sate-ii.1-gtr-alignment-degeneracy /path/to/new/sate-package
```

The destination must not already exist. The snapshot contains only this question's module-based Lean sources, manuscript, license, metadata, and verification workflow. Its project path is `lean`; the monorepo project path is `sate-ii.1-gtr-alignment-degeneracy/lean`.

## Primary sources and credit

Liu et al. (2012), [SATé-II](https://doi.org/10.1093/sysbio/syr095), p. 94 and Appendix 1; Felsenstein (1981), [maximum-likelihood phylogenetics](https://doi.org/10.1007/BF01734359); Tuffley and Steel (1997), [likelihood and parsimony](https://doi.org/10.1007/BF02459419); Casanellas and Steel (2017), [equal-input models and random clusters](https://doi.org/10.1007/s00285-016-1055-8), Proposition 5; Warnow (2012), [gaps and inconsistency](https://doi.org/10.1371/currents.RRN1308).

The original K2P example and the random-cluster representation are credited prior work. The-Anh Vu-Le directed the project; OpenAI Codex (GPT-6 Astra Pro) wrote the proof, formalization, and manuscript. Independent research agents reviewed the mathematics and source-model fidelity, including the complete GTR optimization scope. No human mathematical review has been performed. Apache-2.0.
