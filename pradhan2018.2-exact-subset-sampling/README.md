# Exact counting and uniform sampling for perfect-phylogeny mixtures

**Status: Partial — question `pradhan2018.2`.** This package gives exact,
rejection-free uniform samplers for perfect phylogeny mixture (PPM) solutions.
For distinct frequency profiles, the ancestry-DAG algorithm counts solutions in
`O(n³ 2ⁿ)` integer arithmetic operations and samples in `O(n⁵ 2ⁿ)`, where `n`
counts nonroot mutations. For arbitrary profiles with a specified observed root,
including equal and zero profiles, a root-component recurrence gives
`O(n³ 3ⁿ)` counting and `O(n⁵ 3ⁿ)` sampling. Both accept arbitrary local
restrictions on each vertex's exact child set. A reusable DAG suffix table also
supports repeated samples after `O(n 3ⁿ)` preprocessing.

**A polynomial specialization handles at most two distinct nonzero profiles,
plus any number of zero-profile mutations.** It retains every mutation label,
uses no subset tables, and samples through a top chain, bounded lower chains,
and an independent zero-graft forest. Preprocessing uses `O(mN + N)` exact
arithmetic operations; a draw uses `O(N + z log(z+1))` elementary operations and
exact-random-integer calls. Here `N` is the total number of mutations, `m` the
number of samples, and `z` the number of zero-profile mutations. This class uses
the original sum conditions, without extra label-dependent restrictions.

The original question asks for near-uniform sampling at practical instance
sizes. The structural class now has polynomial exact counting and sampling.
The general algorithms remain exponential, so unrestricted practical scaling
is still open. The result remains Partial for that reason.

The [paper](docs/paper.pdf), [Lean draft](lean/PPMSubset/Main.lean),
[DAG implementation](checks/ppm_sampler.py), and
[general-graph implementation](checks/ppm_cyclic.py), and
[two-profile implementation](checks/ppm_two_profiles.py) explain the same counting and sampling
construction. The Lean proof scripts have been reviewed statically and
mathematically by AI agents; **they have not been compiled or kernel-checked**.
No successful Palomar, Comparator, or NanoDa run is claimed.

## Result

Let `V` be the observed mutations, with one observed root dominating all others
coordinatewise, and let `U` be the nonroot mutations. The distinct-profile
ancestry graph is acyclic. For each vertex `v`, let `a_v(C)` say that `C` is an
allowed exact child set and that its frequencies sum to at most those of `v` in
every sample. A parent map is feasible exactly when its child sets partition `U`
and satisfy all these predicates. Strictly decreasing parent ranks prove that
every such parent map really is a rooted tree.

With `n = |U|` and `Z_v(S,t) = Σ_{C⊆S} a_v(C)t^|C|`, the exact number of trees is

\[
K=\sum_{D\subseteq U}(-1)^{|D|}[t^n]\prod_{v\in V} Z_v(U\setminus D,t).
\]

Inclusion–exclusion forces the selected child sets to cover `U`; total degree
`n` then forces them to be disjoint. Ranked zeta transforms evaluate the formula
in single-exponential time. This is an application of the classical fast subset
convolution framework of Björklund, Husfeldt, Kaski, and Koivisto, not a new
transform. Conditioning the local predicates on parent choices gives exact
uniform sampling and exact edge marginals.

For cyclic ancestry graphs, let `B(S)` count all locally admissible parent maps
on `S` plus the root, and let `A(S)` count root-free maps on `S`; both may contain
cycles. Every such `B` map splits uniquely into its actual root component `T`
and a root-free complement. Thus

\[
B(S)=\sum_{T\subseteq S}H(T)A(S\setminus T),\qquad A(\varnothing)=1,
\]

where `H(T)` counts rooted trees. Subtracting the proper-subset terms computes
`H(S)`. The local coefficient formula computes every `A` and `B` in `O(n³ 3ⁿ)`
operations, with only active parents' predicates included in each subproblem.
The Lean draft proves the actual restriction/gluing bijection, not just an
abstract convolution identity assumed to describe trees.

For the one-sample instance `f_i = 1 − i/(2(n+1))`, `0 ≤ i ≤ n`, every frequency
exceeds `1/2`. Each feasible vertex has at most one child, so the only feasible
tree is the decreasing-frequency chain. Yet its ancestry DAG has `n!` rooted
arborescences. Uniform rejection proposals succeed with probability `1/n!`,
requiring `n!` attempts in expectation. This is a worst-case separation, not a
claim that subset counting is fastest on every input.

## Two positive profiles and arbitrary zeros

Let `a` mutations have the dominating profile `u` (including the fixed root),
`b` mutations have a second nonzero profile `v ≤ u`, and `z` mutations have the
zero profile. Write `d = min_{s:v_s>0} floor(u_s/v_s)`. Every feasible positive
tree is exactly a root-fixed chain on the `a` top mutations and an unordered
bundle of at most `d` lower chains attached at its terminal vertex. Its count is

\[
K=(a-1)!\sum_{\ell=1}^{\min(b,d)}
\frac{b!}{\ell!}\binom{b-1}{\ell-1}
\times
\begin{cases}1,&z=0,\\(a+b)(a+b+z)^{z-1},&z>0.\end{cases}
\]

The first factors are classical Lah counts, and the last is the classical
rooted-forest count. The new Lean modules prove the **actual PPM tree/chain/bundle
bijection and independent zero-graft bijection**, with both inverse laws and
their cardinality products. They do not assume these identities as hypotheses.
The classical list and Prüfer enumerations are explained and credited in the
paper, and are explicitly outside the new Lean targets.

The exact sampler uses uniform permutations/cuts and a weighted Prüfer code.
Exhaustive checks cover 52 frequency instances and 5,637 exact tree
probabilities; independent weighted-code enumeration covers 1,792 forest
probabilities. A reproducible 30,000-mutation instance with 10,000 occurrences
of each profile `1`, `1/3`, and `0` also counted, sampled, and validated without
subset tables. Its count has 385,653 bits. This example is a regression check,
not a broad performance comparison.

## Already answered in the literature

[Qi, Pradhan, and El-Kebir (2019)](https://doi.org/10.1186/s13015-019-0155-6)
already prove counting hardness, constant-factor approximation hardness, and the
absence of a fully polynomial almost-uniform sampler unless `RP = NP`. They also
give an exactly uniform rejection sampler. These published results answer parts
of the original direction and are explicitly credited in the paper and PR.

[EXACT](https://arxiv.org/abs/1908.08623), Section 3.4, already supports exhaustive
tree exploration and exact noisy-data inference on small instances. The present
contribution is a subset-counting bound and its exact uniform self-reduction for
the noiseless model. A bounded search found no previous PPM implementation
of this particular transform; this is not an exhaustive novelty certification.
See [the dated audit](docs/PRIOR_WORK.md) for repository exclusions, search terms,
primary sources, and limits of the novelty claim.

El-Kebir et al. (2015) already permit identical profiles to be collapsed for
reconstruction. That does not directly preserve the labelled uniform law:
`(1, 1/2, 1/2)` has two chains and a star, and one-chain expansion of a collapsed
profile misses the star. The focused repeated-profile literature search found
no prior version of the chain/bundle formula. The 2019 hardness with two
**samples** allows many distinct profiles and does not conflict with this class.

## Files and mathematical correspondence

| Paper result | Lean draft |
| --- | --- |
| Parent/partition bijection and actual root reachability | `parentFamilyEquiv`, `parent_count_eq_families`, `ranked_rooted`, `ppm_feasible_rooted` |
| Cover plus total rank forces a partition | `partition_iff_cover_rank` |
| Polynomial expansion and complete Möbius count | `ranked_product_expansion`, `family_count_mobius`, `parent_count_mobius` |
| Actual feasible-prefix count endpoints and positivity | `prefix_count_zero`, `prefix_count_full`, `prefix_count_positive` |
| Conditional classes and exact uniformity | `prefix_count_step`, `prefix_count_next`, `self_reduction_uniform`, `ppm_self_reduction_uniform` |
| Cyclic root-component decomposition and exact recurrence | `Cyclic.componentEquiv`, `Cyclic.root_component_count`, `Cyclic.empty_A_count`, `Cyclic.tree_count_recurrence` |
| Active-subset parent counting and Möbius transport | `Cyclic.ACount_parentCount`, `Cyclic.BCount_parentCount`, `Cyclic.ACount_mobius`, `Cyclic.BCount_mobius` |
| Exact uniformity for actual general-graph tree maps | `Cyclic.cyclic_self_reduction_uniform` |
| Actual two-profile tree/chain/bundle equivalence | `Profile.twoProfileEquiv`, `Profile.two_profile_equivalence`, `Profile.assemble_parts`, `Profile.root_capacity_card`, `Profile.two_profile_count` |
| Actual deletion/grafting equivalence for zeros | `Profile.zeroGraftEquiv`, `Profile.zero_graft_equivalence`, `Profile.joinZero_parts`, `Profile.zero_graft_count` |
| Full structural product and reciprocal cardinalities | `Profile.fullProfileEquiv`, `Profile.full_profile_equivalence`, `Profile.full_profile_count`, `Profile.full_profile_uniform_mass` |
| Local abundance and marginal normalization | `abundance_nonnegative_iff`, `completion_partition`, `edge_marginal` |
| Unique chain and factorial proposal count | `separation_unique`, `separation_count_one`, `ranked_parent_count`, `rejection_success_probability` |

`lean/PPMSubset/Defs.lean` holds the definitions; `Main.lean` proves the count and
sampling statements; `Separation.lean` proves the rejection example. The
Cyclic modules add root-component restriction/gluing and transport to the generic
coefficient theorem. The Challenge imports only definitions, and Solution restates the same targets.
The Profile modules prove the new structural equivalences on actual root-reaching
parent maps; the reciprocal-cardinality identity is not a stochastic-program theorem.
Arithmetic complexity, the published matrix-factorization characterization,
Python program refinement, classical Lah/Prüfer closed enumeration, and geometric expected waiting time are explicitly
outside the Lean target set. The formal model uses the source's constrained
parent formulation, with its root semantics proved directly.

## Reproduce the computations

Python 3.10 or later is sufficient for the samplers and independent checks; they
use the standard library. Frequencies must be exact integer or rational strings,
not floating-point numbers. JSON rows correspond to mutations, columns to samples.
The implementation preserves original mutation labels after topological sorting.

```sh
python3 checks/verify.py
python3 checks/verify_cyclic.py
python3 checks/verify_two_profiles.py
python3 checks/ppm_sampler.py checks/example.json --samples 5 --method fast
python3 checks/ppm_sampler.py checks/example.json --samples 5 --method suffix
python3 checks/ppm_cyclic.py checks/cyclic-example.json --samples 2
python3 checks/ppm_two_profiles.py checks/two-profile-example.json --samples 2
python3 checks/static_audit.py
python3 checks/package.py
```

The static metadata audit additionally requires `PyYAML` and `jsonschema`.

The recorded DAG checks compare both counters with exhaustive increasing
parent assignments on 84 frequency instances, check 2,007 exact tree
probabilities, 240 exact marginals, 252 arbitrary local-filter instances,
72 forced/forbidden-edge pairs, and eight factorial examples. See
[verification results](checks/verification-results.json) and
[verification scope](docs/VERIFICATION.md). Random sampling frequencies are not
used as the uniformity certificate: the tests evaluate each small tree's exact
rational probability. The general-graph checks add 100 arbitrary local-filter
cases, six Cayley-count regressions, two empty-ground cases, 36 exact-frequency
cases including equal and zero profiles, 163 marginals, 73 exact tree
probabilities, and 81 validated generated trees.

## Lean and Palomar package

The project is pinned to Lean and Mathlib `v4.37.0-rc1`. Commands below are for
later validation and **were not run** as part of this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PPMSubset/comparator.json
```

The [submission guide](submission/README.md) identifies the project path,
Challenge/Solution modules, metadata, and deterministic archive. Intentional
Challenge placeholders are separate from the hole-free proof draft. Source
inspection cannot certify Lean elaboration or kernel acceptance.

## Remaining work and credits

The main outstanding tasks are engineering and benchmarks at practical mutation
counts beyond the two-profile class, and extensions to noisy data and global side constraints. The
general-graph implementation takes a specified observed root. For uniform
sampling when the root is unspecified, choose among feasible roots with weights
equal to their fixed-root solution counts before sampling conditionally. The paper is marked
**Partial** for these reasons.

The `checkpoints/profile_compression` directory retains a derivation and tested
prototype for a fixed number of positive profiles. Its multivariate
generating-function extension is not integrated into the manuscript's theorem
set or the Lean targets; the proved two-profile specialization is the production
result. This records the continuation without presenting the larger route as a
completed formalization.

The-Anh Vu-Le requested and directed the project. OpenAI's AI agents developed
the mathematics, implementation, Lean drafts, literature audit, and manuscript;
separate agents reviewed the mathematical correspondence. No human review is
claimed. The subset-transform framework and prior PPM characterizations are
credited to their authors. License: Apache-2.0, following the repository
[license](LICENSE).
