# Metric and hypermetric compatibility strengthen alignment projection bounds

**Question:** `kobayashi1998.2` (Kobayashi and Imai, 1998): develop stronger and more efficient estimators for exact multiple sequence alignment.

The sum-of-pairs costs induced by one common alignment obey triangle inequalities whenever the score on letters **and gaps** is a metric. Adding these constraints strengthens the projection LP with post-hoc pattern weights without computing larger alignment subproblems.

The concrete result uses five strings, **AB, ABA, B, BAB, BAA**, with unit mismatch and unit linear gap cost. All exact pair and triple optima give a projection-only bound of **17**. One additional triangle inequality raises the bound to **18**, the true optimum. This improvement survives integer rounding.

A second instance, **AB, BB, BA, B, A**, separates the full hypermetric family from every triangle inequality: all exact pair/triple costs plus triangles give **13**, whereas hypermetric constraints give exactly **40/3**, rounding to the attained optimum **14**. A seven-column cut decomposition certifies the rational point against every integer hypermetric inequality, not merely the one pentagonal inequality needed by the lower bound.

The general results allow arbitrary finite numbers of sequences, arbitrary lengths, any finite pattern family, and rational metric column costs. They prove:

- Actual alignment pair costs obey the metric inequalities.
- Finite rational dual certificates give valid lower bounds; an external LP solver is not trusted.
- A fixed certificate, and any finite pointwise maximum of fixed certificates, preserves one-step consistency when its input bounds are consistent.
- The full primal relaxation is admissible, zero at the goal and consistent when reoptimized at every suffix state, with exact projection values and either metric or all integer hypermetric constraints. This uses real infima of rational feasible objective values and does not assume a minimizing vector exists.
- Every pair and triple optimum in the strict example is certified by Bellman tables and an attaining alignment.
- Under unit mismatch/gap scores on any finite alphabet, actual pair vectors satisfy every integer hypermetric inequality; a second exact instance proves the stronger relaxation can matter.

## Status and scope

This is a theoretical strengthening within the original authors' estimator program. The broad research direction remains **partial**. No general speedup or improved biological alignment accuracy is claimed. Affine gaps and nonmetric scoring matrices are outside the metric-column theorem.

Higher-dimensional projection bounds themselves are established work: Kobayashi–Imai (1998) already use them, and Skjelnes–Gnad–Seipp (ECAI 2024) already optimize weights for arbitrary pattern collections. This package compares against their scalar post-hoc projection LP with the original projected scoring functions fixed. Optimal cost partitioning that recomputes projected problems under different transition costs requires a separate comparison. The contribution here is the extra compatibility information and the two strict instances; historical priority beyond the sources reviewed has not been independently established.

Hypermetric inequalities for cut metrics are also classical. The manuscript attributes them to the existing polyhedral literature and provides a direct proof from alignment columns. The general consistency of heuristic maxima and the use of a separate LP at each search state are established search techniques; the added result checks the full alignment relaxation and its compatibility constraints directly.

**All 25 targets passed Lean compilation, the exact Palomar statement/model comparator, and the Lean, nanoda and con-ron kernel checks.** The axiom audit reports only Lean's standard axioms. See `VALIDATION.md` for the recorded CI run and reproducible commands.

The general lemmas use actual lists of alignment columns. A new correspondence theorem connects `Aligns` directly to the standard monotone lattice paths, preserving the emitted columns and their cost. It includes every finite valid path, with any number of idle all-gap moves. The exact optima 18 and 14 are consequently stated directly over ordinary alignments as well.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: self-contained draft and theorem-to-Lean correspondence.
- `lean/MetricProjection/Defs.lean`: alignment, scoring, metric and certificate definitions.
- `lean/MetricProjection/Main.lean`: restriction, admissibility and consistency proofs.
- `lean/MetricProjection/Grid.lean`: finite-state Bellman certificates and projection of paths.
- `lean/MetricProjection/WitnessData.lean`: finite tables and attaining paths.
- `lean/MetricProjection/Witness.lean`: kernel checks and the exact 17-versus-18 theorem.
- `lean/MetricProjection/Hypermetric.lean`: the full integer hypermetric family for unit-score alignment columns.
- `lean/MetricProjection/HypermetricData.lean`, `HypermetricWitness.lean`: the 13-versus-40/3-versus-14 example and cut certificate.
- `lean/MetricProjection/ReoptimizationDefs.lean`, `Reoptimization.lean`: exact projected suffix values, nonempty bounded full relaxations, admissibility and unrestricted reoptimization consistency.
- `lean/MetricProjection/GridBridge.lean`, `ColumnWitness.lean`: column/path correspondence, consistency at actual suffix states and ordinary-alignment optimum statements.
- `lean/palomar/MetricProjection/`: Challenge, Solution, comparator configuration and registry metadata.
- `checks/reproduce.py`: independent exact reproduction using Python's standard library.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake comparator --config palomar/MetricProjection/comparator.json
cd ..
python3 checks/reproduce.py
```

These commands work from the question directory in the monorepo or from the root of the isolated submission archive. To run the exact comparator with all three kernels, execute the appropriate helper **from `lean/`**:

```sh
# Isolated submission archive: lean/ is immediately below the archive root.
bash ../.github/scripts/verify_alignment_comparator.sh

# Monorepo: lean/ is below kobayashi1998.2-metric-projection-bounds/.
bash ../../.github/scripts/verify_alignment_comparator.sh
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The only admitted statements belong to the intentionally unproved Palomar Challenge; the library and Solution proofs contain no `sorry`, native-decision proofs or extra axioms. The comparator helper explicitly selects the bundled nanoda and con-ron kernels in addition to Lean's default kernel. On Linux it requires Bubblewrap and permission to create unprivileged user namespaces, as configured in the repository workflow. See `VALIDATION.md` for the actual checks run.

## Original and closest sources

- Kobayashi and Imai, *Improvement of the A* Algorithm for Multiple Sequence Alignment* (1998), pp. 120–130; the research direction is on p. 130. [DOI](https://doi.org/10.11234/gi1990.9.120)
- Carrillo and Lipman, *The Multiple Sequence Alignment Problem in Biology* (1988). [DOI](https://doi.org/10.1137/0148063)
- Colbourn and Kumar, *Lower bounds on multiple sequence alignment using exact 3-way alignment* (2007). [DOI](https://doi.org/10.1186/1471-2105-8-140)
- Skjelnes, Gnad and Seipp, *Cost Partitioning for Multiple Sequence Alignment* (ECAI 2024), especially the post-hoc LP and Theorem 9. [Paper](https://mrlab.ai/papers/skjelnes-et-al-ecai2024.pdf)
- Deza and Laurent, *The Fibonacci and Parachute Inequalities for ℓ1-Metrics* (1992), p. 55, for the classical hypermetric family. [Paper](https://www.fq.math.ca/Scanned/30-1/deza.pdf)
- Pommerening, Röger and Helmert, *Getting the Most Out of Pattern Databases for Classical Planning* (IJCAI 2013), for post-hoc LP optimization. [Paper](https://ijcai.org/proceedings/2013/0347.pdf)
- Pommerening, Röger, Helmert and Bonet, *LP-based Heuristics for Cost-optimal Planning* (ICAPS 2014), for state-dependent LP bounds. [Paper](https://ai.dmi.unibas.ch/papers/pommerening-et-al-icaps2014.pdf)
- Lelis et al., *Heuristic Subset Selection in Classical Planning* (IJCAI 2016), §3, explicitly records the standard maximum-consistency fact. [Paper](https://ijcai.org/proceedings/2016/0451.pdf)
- Fast Downward developers, release 23.06 evaluator documentation, records consistency of operator-counting LP bounds under consistent constraint generators. [Documentation](https://www.fast-downward.org/23.06/documentation/search/Evaluator/)

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematics, Lean proofs, computations and draft. No human line-by-line review is claimed. Apache-2.0, as in the parent repository.
