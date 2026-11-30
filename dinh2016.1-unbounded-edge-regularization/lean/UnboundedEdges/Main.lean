import UnboundedEdges.Markov
import UnboundedEdges.Regularization

/-!
Main declarations, all in namespace `UnboundedEdges`:
* `markov_uniform_tail`: no upper edge-length bound, arbitrary finite-state kernels;
* `semigroup_pendant_floor`: the only length restriction is the retained pendant floor;
* `minimizer_exists`, `penalty_localization`, `ae_regularized_consistency`;
* `localized_rate`: explicit conditional parameter-rate transfer.

The graph/BHV/CTMC identification boundary is documented in the paper and theorem map.
This is a source-reviewed, uncompiled draft. No kernel-verification claim is made.
-/
