# Frequency-filtered perfect-phylogeny uniqueness

Progress on **`gusfield2002.3`**, the probabilistic uniqueness question for perfect-phylogeny haplotyping.

**Status: manually audited Lean draft; kernel and Comparator not run.** The library and Solution contain complete proof-term drafts with no `sorry`, `admit`, `native_decide`, or additional axiom declarations. This is not a claim of successful compilation. The Challenge has the 12 intentional submission holes.

## Result

Fix any compatible binary haplotype matrix on **2n labelled chromosome copies**, with both alleles of every column occurring at least **s > 0** times. Uniformly pair those copies without replacement. Then

\[
\Pr(\text{nonunique phase})
\le\sum_{A\in\mathcal W}q(n,|A|)
\le\left\lfloor\frac{2n}{s}\right\rfloor q(n,s),
\qquad q(n,a)=\frac{2^a\binom na}{\binom{2n}a},
\]

with `q(n,a) = 0` for `a > n`. Here `W` is the family of distinct inclusion-minimal allele shores. Those shores are pairwise disjoint, so there are at most `floor(2n/s)` of them. An internal matching edge in each shore supplies the classical both-homozygotes uniqueness certificate.

For `n > 0`, the draft also proves

\[
\Pr(\text{nonunique phase})
\le\left\lfloor\frac{2n}{s}\right\rfloor
\exp\!\left[-\frac{s(s-1)}{2(2n-1)}\right].
\]

The bound has **no dependence on the number of sites**. It permits repeated haplotypes, repeated columns, arbitrary compatible genealogies, and rare complete haplotypes. No independence of columns or witness events is assumed. With a fixed allele fraction `rho > 0` and `s = ceil(2 rho n)`, the finite bound decreases exponentially as `n` grows.

## Relation to the original question

The exact theorem covers **frequency-filtered data**. Chung–Gusfield's author version describes uniform pairing in §4, p. 8, and a **5% minimum-allele-frequency rule** in §6.1, pp. 9–10. At that frequency there are at most 20 witnesses. This provides a rigorous uniform guarantee for the filtered model; it does **not** settle an unfiltered Kingman/coalescent version of the original `m log m` conjecture.

The estimate is conservative. At 5%, `n=3000` gives failure probability at most `0.007630346`, and `n=5000` gives at most `0.000039422`. It does not reproduce the much smaller empirical transition. The package also proves a deterministic boundary: two private mutations on opposite homologues of one individual force ambiguous phase. It makes no probabilistic coalescent claim about that event.

The both-homozygotes criterion is **Bafna et al., Theorem 13**, reproved here. Prior probabilistic haplotype-reconstruction work and the earlier empirical observation of roughly site-independent sample requirements are credited. The proposed contribution is the minimal-shore reduction together with the explicit uniform finite-matching bound; see [source-audit.md](docs/source-audit.md).

## Contents

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Self-contained draft manuscript and rendered paper |
| `lean/FrequencyUniqueness/Defs.lean` | Actual matrices, dosages, phase equivalence, shores, and finite probability experiment |
| `lean/FrequencyUniqueness/Shores.lean` | Minimal-shore structure and packing |
| `lean/FrequencyUniqueness/Phase.lean` | Genotype-level uniqueness proof |
| `lean/FrequencyUniqueness/Matching.lean` | Uniform restriction, injection counting, exact matching probability |
| `lean/FrequencyUniqueness/Main.lean` | Data-dependent and uniform finite bounds |
| `lean/FrequencyUniqueness/Envelope.lean` | Product formula and exponential bound |
| `lean/FrequencyUniqueness/Boundary.lean` | Private-mutation ambiguity |
| `lean/palomar/FrequencyUniqueness/` | Independent Challenge, Solution, Comparator configuration, v0.4 metadata |
| `checks/verify.py` | Independent exhaustive finite mathematics checks |
| `checks/sample_bound.py` | Exact rational sample-bound calculator |
| `checks/check_draft.py` | Static alignment and proof-source checks |
| `REVIEW.md` | Independent manual review and checks actually run |

## Paper-to-Lean map

All names below are in `FrequencyUniqueness`. Palomar wrappers are in `FrequencyUniquenessChallenge`; the complete correspondence is in `checks/targets.json`.

| Manuscript | Lean declaration(s) |
|---|---|
| Lemma 1: containment, disjointness, packing | `contains_minimal`, `minimal_shores_disjoint`, `matrix_witness_packing` |
| Theorem 2: classical uniqueness certificate | `both_homozygotes_unique` |
| Corollary 3: minimal-shore certificate | `witness_certificate_unique` |
| Lemma 4: exact probability and product | `matching_no_hit_exact`, `no_hit_product` |
| Lemma 4: envelope and monotonicity | `no_hit_exponential`, `no_hit_probability_le` |
| Theorem 5: finite bounds | `filtered_uniqueness_exact_bound`, `filtered_uniqueness_bound` |
| Corollary 6: exponential frequency bound | `filtered_uniqueness_exponential` |
| Proposition 7: singleton obstruction | `private_pair_ambiguous` |

The formal compatibility predicate is exactly the classical binary four-gamete condition. The standard equivalence with existence of a perfect phylogeny is attributed in the paper rather than separately formalized. The probability space consists of all permutations of labelled chromosome copies. Unique phase means the unordered haplotype pair of each individual; it does not assert uniqueness of unobserved tree refinements. The asymptotic reading of the explicit exponential bound is prose, not an additional formal limit theorem.

## Verification performed

```sh
python3 checks/verify.py
python3 checks/check_draft.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/sample_bound.py 3000 --maf 1/20
```

The independent checker passed on **4,017 compatible matrices**, **17,881 matrix–pairing instances**, **49 exact matching formulas**, and **230 private-mutation relocations**. It enumerates all unordered compatible resolutions for each tested matrix size, rather than checking only the supplied phasing. The stored report is `checks/verification.json`.

Static checks found identical shared definitions and all 12 Challenge/Solution signatures. They found no proof holes or extra axiom declarations in the library or Solution. Two agents independently reviewed the mathematical chain; Mathlib APIs used for injection counting and finite fibers were inspected directly. These are draft checks and do not establish elaboration, termination, kernel acceptance, or computed axiom dependencies.

## Submission and reproduction

The project pins **Lean 4 and Mathlib `v4.37.0-rc1`** with a committed dependency manifest. From `lean/`, the future kernel-checking commands are:

```sh
lake build FrequencyUniqueness Palomar
lake env lean scripts/Audit.lean
```

They were not run. The Palomar entry points are `FrequencyUniqueness.Challenge` and `FrequencyUniqueness.Solution`, with configuration at `lean/palomar/FrequencyUniqueness/comparator.json`. The Challenge imports only Mathlib; its copied definitions contain no theorems. The Solution imports the complete proof library. `formalization.yaml` follows schema v0.4 and records the uncompiled status and intended standard axioms explicitly.

To render the manuscript using Tectonic:

```sh
tectonic --untrusted --keep-logs docs/paper.tex
```

No external Palomar submission or acceptance is claimed. The manuscript and code were produced with AI assistance and remain research drafts requiring human review.
