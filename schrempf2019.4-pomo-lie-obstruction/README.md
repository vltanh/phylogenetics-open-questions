# Lie closure in boundary-mutation population models

Research on **schrempf2019.4**, the proposal to use nonreversible Lie–Markov mutation models in PoMo. **Scope: a structural partial answer; the original modeling and software question remains open.**

**Validation status:** the complete Lean project, axiom audit, Palomar comparator, NanoDa kernel check, and independent exact checks passed in [CI job 141367545388](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46269681792/job/141367545388) at commit `e4f33783f5edecd95055d88dfba6f442df162852` on 2026-11-29. Independent mathematical and novelty review remains outstanding.

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Lean proof](lean/PoMoLie/Main.lean) · [Palomar package](lean/palomar/PoMoLie/)

## Result

For every finite allele alphabet and every population size **N ≥ 3**, consider the complete boundary-mutation PoMo matrices

`Q(d,q) = d D + M(q)`.

Here `D` is one fixed drift profile along the allele-frequency chains, `d` scales drift, and `q` contains arbitrary directed boundary mutation rates. If the two endpoint drift rates are nonzero, every real linear subspace of these matrices that is closed under commutators and contains a nonzero drift component consists of **scalar multiples of one generator**.

Thus an unchanged PoMo model cannot acquire Lie closure just by choosing a Lie–Markov mutation model. Independently changing the mutation-to-drift ratio already violates closure, even when the mutation pattern is fixed. This applies to neutral Moran drift and, more generally, common drift profiles with equal up/down rates at each polymorphic state and nonzero endpoint rates.

The proof uses an exact coordinate. In the row-source convention, for `a < b`,

\[
[Q(d_1,q_1),Q(d_2,q_2)]_{F_a,P_{ab,1}}
=(d_2q_{1,ab}-d_1q_{2,ab})\frac{N-1}{N}.
\]

The target has two copies of `b`, so the original generator forbids this direct jump. The analogous coordinate from the other end of each chain covers the reverse mutation rate. The formalization defines the whole finite state space and actual matrix multiplication; this identity is proved from those entries.

## What this settles

The scalar-line theorem classifies linear Lie models *inside the standard PoMo generator space*. It is an obstruction to transferring mutation-model closure to the full population process. It does not prevent epoch-dependent PoMo inference, multiplication of transition matrices, or useful nonreversible models. It does not establish non-embeddability of every individual product.

The original request includes inference and implementation questions that remain open. Nonreversible PoMo mutation was already implemented by [Borges et al. (2022)](https://doi.org/10.1111/2041-210X.13980), and is credited. The present manuscript claims no new implementation. The size `N = 2` is checked computationally but is outside the uniform theorem proved here. The minimal enlarged Lie space and independently changing drift profiles remain open.

## Formal statements

| Result | Declaration |
| --- | --- |
| Complete population-state and matrix definitions | `State`, `mutation`, `drift`, `generator` in `Defs.lean` |
| Unique two-step products | `product_second`, `product_penultimate` |
| Forbidden commutator coordinates | `commutator_second`, `commutator_penultimate` |
| Support-preserving Lie extension impossible | `no_lie_extension` |
| Proportionality of every directed mutation coefficient | `proportional_rates_of_commutator_mem` |
| Any Lie model with drift lies in a scalar line | `lie_model_is_scalar` |
| Fixed mutation pattern, varying mutation/drift ratio | `mutation_scaling_obstruction` |
| Moran endpoint positivity | `moran_first_pos`, `moran_last_pos` |

## Reproduction

Lean and Mathlib are pinned at `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake build Palomar
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/PoMoLie/comparator.json
cd ..
python3 checks/verify.py
cd docs
pdflatex paper.tex
pdflatex paper.tex
```

The four `sorry` declarations in `Challenge.lean` are deliberately unproved submission tasks. The library and `Solution.lean` must contain none. The solution restates the challenge statements verbatim and proves them from the library; copied definitions are checked by the synchronization script. The comparator requires its usual sandbox support and NanoDa availability.

The successful CI run executed `lake build` with both `PoMoLie` and `Palomar` as default targets, `lake env lean scripts/Audit.lean`, `lake env lake comparator --config=palomar/PoMoLie/comparator.json`, and `python3 checks/verify.py`. All ten audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`; none depends on `sorryAx`. The comparator checked all four submission theorems, and its independent NanoDa kernel accepted the solution. The shared-definition synchronization check also passed locally.

The independent Python check uses exact fractions and constructs the full matrices separately. It passed **630 directed commutator-coordinate checks**, for `K = 2,…,6` and `N = 2,…,10`, and checks zero row sums. It is supplementary validation rather than the proof.

## Literature and novelty audit

- [Schrempf et al. (2019), DOI 10.1093/molbev/msz043](https://doi.org/10.1093/molbev/msz043): original question in the closing Discussion; PoMo matrix definitions in Materials and Methods, equations (1)–(3).
- [Sumner, Fernández-Sánchez, and Jarvis (2012)](https://doi.org/10.1016/j.jtbi.2011.12.017): general Lie–Markov framework.
- [Woodhams, Fernández-Sánchez, and Sumner (2015)](https://doi.org/10.1093/sysbio/syv021): hierarchy of nucleotide Lie models.
- [Sumner (2017)](https://doi.org/10.1017/S1446181117000359): relation between multiplicative closure and Lie algebras.
- [Borges et al. (2022)](https://doi.org/10.1111/2041-210X.13980): existing nonreversible and arbitrary-alphabet PoMo implementation.

Searches on 2026-11-29 for PoMo/boundary mutation together with Lie algebra, commutator, and multiplicative closure found the original proposal and the general theory, but no statement of this scalar-line result. This is not a guarantee of novelty. Independent expert review is still needed.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, Lean sources, independent checks, and manuscript. No author of the cited papers was contacted. Apache-2.0, as in the parent repository.
