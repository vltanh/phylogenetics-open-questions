# Paper–Lean correspondence

All new numbered statements in `docs/paper.tex` use the same event-generator
and transition-function hypotheses as the Lean code. No claimed derivative
bound or injectivity conclusion is a field of the model.

## Model definitions

`EventGenerator` contains an integer size and a finite list of nonnegative
event rates/outcomes. `Growth G C B` asserts `C > 0`, total event rate at most
`C(1 + H(x))`, and one-event size increase at most `B`.

`Transition G` contains nonnegative probability rows, their sums, identity at
time zero, right continuity at zero, Chapman–Kolmogorov, and the **finite
backward Kolmogorov equation** with generator row
`(x,-rate x) :: events x`. The equation is the only differentiability input.

Finite signed measures are `Packet S = List (S × ℝ)`. Repeated states and
negative coefficients are permitted. `coefficient` combines equal states;
`variation` of an uncombined packet can exceed the total variation of its
represented measure. The proof only uses it as an upper bound. A finite
probability mixture is a special case, and equality of coefficients is equality
of its aggregated supports and weights.

The paper specializes to countable states. The formal summability interface
does not require an additional countability assumption; it also covers the
same algebraic statement on a type carrying summable stochastic rows.

## Exact exported targets

Each name below has a library proof in namespace `BlockIndel` and an identical
Palomar target in namespace `BlockIndelChallenge`.

| Paper item | Declaration |
| --- | --- |
| Lemma 3.1: support growth | `bounded_powers` |
| Lemma 3.1: exact product bound | `powers_variation_product` |
| Lemma 3.1: factorial bound | `powers_variation_factorial` |
| Lemma 3.2: first derivative | `evolve_hasDerivAt` |
| Lemma 3.2: right continuity | `evolve_continuous_zero` |
| Lemma 3.2: all finite differentiability orders | `evolve_contDiffOn` |
| Lemma 3.2: generator-power derivative identity | `evolve_iteratedDeriv` |
| Lemma 3.2: uniform factorial derivative estimate | `evolve_derivative_bound` |
| Main proof: finite signed Chapman–Kolmogorov | `evolve_chapman` |
| Main proof: zero persists forwards | `evolve_zero_future` |
| Lemma 3.3: Taylor backward uniqueness | `backward_uniqueness` |
| Theorem 2.1: initially size-bounded packet | `finite_signed_injective_bounded` |
| Theorem 2.1: arbitrary finite signed initial law | `finite_signed_injective` |
| Theorem 2.1: two finite initial laws are equal | `finite_initial_laws_identifiable` |
| Corollary 2.2: initial-state identifiability | `initial_state_identifiable` |
| Corollary 2.2: a distinguishing observation exists | `distinct_initial_states_separated` |
| Corollary 2.2: finite candidate family, finite observations | `finite_observation_separation` |

`flat_point_backward` and `backward_zero_step` prove the two internal steps
of Lemma 3.3. Packet arithmetic and summability lemmas support the listed targets.
The independent Challenge imports only Mathlib and copies all 16 semantic
definitions exactly. Its 17 deliberate benchmark placeholders are replaced by
library proofs in Solution. `sync_submission.py --check` verifies the full
statement text and definition copy; Comparator is configured but has not run.

## Explicit background boundary

The following are explained or applied in the paper, but are **not new formal
targets** and are not represented as proved by these Lean scripts:

- Standard construction of the conservative process, the pure-birth
  nonexplosion criterion, and the resulting Kolmogorov equations. The formal
  theorem starts with the explicitly specified stochastic transition function.
- Interpretation of the general theorem for string event rules. The concrete
  example is checked computationally on finite inputs; its displayed all-length
  linear bound and one-way edge have direct proofs in the text.
- The published Fan–Roch (2018) consistency theorem for bounded-height
  big-bang trees, used after establishing its identifiability hypothesis.
- The credited adaptive-uniformization forward representation and its
  computability interpretation. The supplied rational program checks concrete
  certificates; it is not a new formal efficient reconstruction algorithm.

The original broad question remains **Partial**. Source-level review and
signature matching do not constitute Lean kernel verification.
