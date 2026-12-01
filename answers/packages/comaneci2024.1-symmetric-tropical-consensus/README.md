# Regular consensus from the symmetric tropical Fermat–Weber problem

Comăneci and Joswig ask whether the **symmetric** tropical Fermat–Weber objective
can define a regular consensus rule: one that is unanimous, anonymous, and neutral
under taxon relabeling ([2024, Sections 5.2–5.3 and 6](https://doi.org/10.1007/s10107-023-01996-8);
catalogue question `comaneci2024.1`). An optimization problem with several optimal
trees needs a rule for choosing one of them.

This directory gives such a rule for every finite nonempty sample and every finite
taxon set with at least two elements. The selected tree is a **global symmetric
tropical Fermat–Weber optimum**, lies in the sample's tropical convex hull, and is
both Pareto and co-Pareto on rooted triplets. Two linear programs and an explicit
max–min projection compute it. The construction and proof are in
[the draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).

**Verification status:** the complete proof library, standalone Challenge, and
Solution compile with Lean 4.37.0-rc1. The strict axiom audit passes all **93**
named library and solution results, including their dependencies, using only
`propext`, `Classical.choice`, and `Quot.sound`. All eleven challenge/solution
statements and the copied definitions match exactly. The proof library and
Solution have no `sorry`. The exact rational implementation checks also pass.
See [the verification record](checks/verification.json). Human mathematical review
is pending; Comparator and Palomar submission remain outstanding as described below.

## The selector

For a vector (x\in\mathbb R^I), write (p(x)=\max_i x_i). The symmetric
tropical distance is

$$
d_{\mathrm{tr}}(x,y)=p(x-y)+p(y-x).
$$

Let (\mathrm{FW}(v)) minimize the sum of distances to the sample (v_s).
Let (g(v)) be the coordinatewise greatest member of

$$
\{x\in\mathrm{FW}(v):x\leq0\}.
$$

The proposed consensus is

$$
\mathcal C(v)_i
=\max_s\left(v_{si}+\min_j(g(v)_j-v_{sj})\right).
$$

It is characterized as the **greatest member of the sample's tropical hull that
is a global Fermat–Weber optimum and lies below zero**. It automatically has
maximum coordinate zero. Independently changing the common additive constant of
any input leaves the result unchanged, so the rule is defined on projective tree
coordinates.

The Lean entry point states the characterization directly:

```lean
theorem hullConsensus_spec (v : σ → ι → ℝ) :
    IsGreatest {x | InHull v x ∧ IsFW v x ∧ x ≤ 0} (hullConsensus v)
```

The hypotheses on the coordinate and sample types are only `Fintype` and
`Nonempty`. For the tree application, coordinates are ordered distinct taxon
pairs, with symmetry and the ultrametric inequality imposed explicitly. The
duplicated ordered coordinates do not change the tropical distance. The theorem
supplies a symmetric optimum even though the ambient LP permits arbitrary real
coordinate vectors.

## Why it works

The range function is lattice submodular. Consequently the Fermat–Weber set is
closed under coordinatewise maximum. Continuity and a compact sublevel argument
give existence; the set is also closed and invariant under adding constants.
These facts imply that its part below zero has a greatest element. Maximizing
the sum of coordinates selects that element uniquely.

The max–min formula is the greatest tropical-hull point below its argument. It
is monotone, commutes with shifts, and is nonexpansive for the tropical distance.
It fixes every sample point, so projecting a global optimum cannot increase
any distance to the sample and preserves optimality. The hull consists of
ultrametrics when its generators do. Greatestness gives anonymity and neutrality;
zero loss gives unanimity. Every tropical combination preserves unanimous strict
and weak coordinate comparisons, giving the two rooted-triplet properties.

## Paper and formal statements

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1: greatest normalized hull optimum | `hullConsensus_spec`, `hullConsensus_peak` |
| Theorem 1: regularity and projective inputs | `hullConsensus_unanimity`, `hullConsensus_anonymity`, `hullConsensus_neutrality`, `hullConsensus_shift_sample` |
| Theorem 1: rooted-triplet comparisons | `hullConsensus_pareto`, `hullConsensus_copareto` |
| Theorem 1: tree application | `hullConsensus_ultrametric`, `hullConsensus_taxon_neutrality` |
| Lemma 2: lattice submodularity | `tropicalDist_submodular`, `IsFW.sup` |
| Lemma 3: attainment and closedness | `exists_fw`, `isClosed_fw`, `IsFW.shift` |
| Lemma 4: greatest selection | `exists_greatest_below`, `greatestFW_spec`, `greatestFW_unique_sum_maximizer` |
| Lemma 5: tropical hull projection | `hullProject_le`, `le_hullProject`, `hullProject_nonexpansive`, `hullProject_fw` |
| Proposition 6: exact two-LP specification | `lp_sublevel_exact`, `two_lp_attainment`, `two_lp_selector` |

The formalization proves the finite-dimensional mathematical statements in the
paper, including the exact optimization specification. The standard interpretation
of ultrametric coordinates as equidistant trees and the general polynomial-time
LP theorem are background. The Python implementation and its certificate checker
are separate from Lean and are not extracted from its proofs.

## Executable algorithm

With (q) coordinates and (m) samples, both LPs use (q+2m) variables. The first
minimizes the sum of residual ranges under (x_i\leq0); the second maximizes
$\sum_i x_i$ on the optimal face. There are (2mq+q) inequalities in the first
LP and one additional inequality in the second. Projection takes (O(mq))
arithmetic operations.

[`algorithm/consensus.py`](algorithm/consensus.py) uses SciPy/HiGHS to propose
solutions, then checks exact rational primal and dual certificates. Accepted
solutions satisfy all inequalities, dual sign constraints, stationarity, and zero
duality gap over Python's `Fraction` arithmetic. Failed rational reconstruction
raises an error. The checks remain active with `python -O`.

```sh
python3 -m pip install numpy scipy
python3 algorithm/consensus.py algorithm/example.json --output consensus.json
python3 checks/verify.py
```

[`algorithm/example.json`](algorithm/example.json) provides a ready-to-run majority quartet sample. The input is a JSON list of symmetric ultrametric matrices on the same taxa.
Integers and rational strings such as `"3/2"` are accepted. Diagonal entries are
ignored. The returned off-diagonal coordinates have maximum zero, so they may be
negative; they represent a projective ultrametric. The output includes both LP
certificates and the tropical-hull coefficients.

The implementation checks passed **42 exactly certified LP solves** across
unanimous, conflicting, and majority quartet samples, with checks of anonymity,
taxon relabeling, repeated samples, and unanimous strict and weak comparisons.
These finite examples test the implementation; the unrestricted-size claims are
the subject of the Lean proof.

## Reproduction and Palomar

Lean and Mathlib are pinned at `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_alignment.py
lake env lake comparator --config=palomar/TropicalConsensus/comparator.json
```

The audit rejects every axiom except `propext`, `Classical.choice`, and
`Quot.sound`, checking all 82 named library results and all eleven solution entry
points and their transitive dependencies. The alignment check confirms exact
copied definitions, identical challenge/solution statements, and no placeholders
in the proof library. The eleven `sorry`s in the independent challenge are its
intended unsolved problem statements.

The submission files are in
[`lean/palomar/TropicalConsensus/`](lean/palomar/TropicalConsensus/):
`Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`.
The project path is `comaneci2024.1-symmetric-tropical-consensus/lean`.
Comparator/NanoDa verification and Palomar submission have **not** been completed.
The container's bubblewrap restriction blocks Comparator with
`NETLINK_ROUTE: Operation not permitted`; the prepared configuration can be run
in an environment permitting its sandbox.

Rebuild the paper with `latexmk -pdf paper.tex` from `docs/`.

## Prior work and scope

The regular symmetric-consensus question is from
[Comăneci–Joswig](https://doi.org/10.1007/s10107-023-01996-8).
The symmetric objective and its ordinary convex optimum set were studied by
[Lin–Yoshida](https://doi.org/10.1137/16M1071122).
[Sabol–Barnhill–Yoshida–Miura](https://doi.org/10.1007/s00454-026-00864-4)
establish the polytrope and minimum-cost-flow structure.
[Comăneci](https://doi.org/10.1007/s00186-024-00869-w) studies tropical convexity
in location problems, and
[Cox–Sabol–Talbut–Yoshida](https://doi.org/10.1007/s10013-026-00799-6)
prove optimality preservation under projection to matroid ultrametrics.
The present contribution is the canonical hull selector with regularity,
greatestness, and an explicit two-LP implementation; those earlier geometric
results are credited rather than claimed as new.

Statistical consistency under gene-tree sampling models, empirical comparative
accuracy, and continuity across changes of optimal face remain separate questions.
No claim about ordinary vertex enumeration or uniqueness of every Fermat–Weber
set is made.

## Credits and license

The-Anh Vu-Le directed the task. OpenAI Codex (GPT-6 Astra Pro) developed the
construction, proof, formalization, implementation, and draft; a coordinating
agent reviewed the mathematical argument. Human mathematical review is pending.
See the Palomar metadata for provenance. Apache-2.0, as in the repository
[`LICENSE`](../../docs/LICENSE).
