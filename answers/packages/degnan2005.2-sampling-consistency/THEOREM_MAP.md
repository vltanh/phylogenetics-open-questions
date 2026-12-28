# Paper and formal statements

All names below are in namespace PairRates; independent target statements
use PairRatesChallenge and the same definitions.

| Paper | Exact scope | Lean target |
|---|---|---|
| Lemma 2.1 | First three powers of the concrete backward generator | generator_jets |
| Lemma 2.2 | Polynomial square identity | defect_identity |
| Theorem 2.3 | Second/third defects iff each reachable post-merger rate equals the pair rate | pair_compatible_iff |
| Theorem 2.3 | All generator coefficients iff second/third defects | all_orders_iff |
| Corollary 2.4 | Nonnegative cubic defect after second-order matching | third_defect_nonnegative |
| Theorem 3.1 | Complete local rule, including zero-rate boundaries | triple_compatible_iff |
| Corollary 3.2 | Positive-rate rigidity | positive_rigidity |
| Corollary 3.3 | Nonnegative extensions iff the initial-rate rule | extension_iff |
| Theorem 3.4 | Unique second-order calibration | second_order_unique |
| Theorem 3.4 | Calibration satisfies all three equations | second_order_calibration |
| Example 3.5 | Exact 1,1,2;2,2,1/2 cubic obstruction | sharp_order_witness |
| Theorem 4.1 | Every triple extends iff the positive-edge row rule holds | kernel_characterization |
| Theorem 4.1 | Positive adjacency plus equality is an equivalence relation | component_equivalence |
| Theorem 4.1 | Equal rates on all distinct-label edges within a component | component_edge_uniform |

Helper results prove absorbing/left/right generator iterates, the all-order
induction, second-order product equations, and equality of rates on stars.
The helper different_components_zero proves the final sentence of Theorem 4.1.

The formal theorem does not define PairCompatible as equality of probability
laws. It defines two explicit polynomial equations and proves equivalence
to every power of the actual finite generator having the isolated-pair
coefficient. The established finite-CTMC formula P(t)=exp(tQ) converts this
to survival-law equality. The paper gives and cites that bridge; no hidden
probabilistic assumption is introduced as a Lean axiom.

The global target characterizes matrices whose every triple extends.
Independent Kingman chains realize the resulting components. This is
cited background, not a claimed mechanization of stochastic processes.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
