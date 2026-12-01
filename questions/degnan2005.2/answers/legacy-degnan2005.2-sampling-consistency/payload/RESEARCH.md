# Research record

## Selection

degnan2005.2 is a 2005 model-extension question with no matching directory
in the inspected prior-work index. Three-lineage calculations settle a
structural subquestion for arbitrarily many labels and give short
obstruction certificates. Prior deep-coalescence, anomaly, and unrooted
density work was excluded.

## Established

- The concrete finite generator yields the first three survival coefficients.
- A square identity gives the complete third-order criterion, including zeros.
- That criterion forces equality at every generator order.
- Every positive initial triple passes second order after a unique calibration;
  order three is sharp.
- Initial kernels on arbitrarily many labels are exactly equal-rate clique
  components. An exact recognizer returns components or a bad triple.

## Scope decisions

Rates after unreachable states are free. The global theorem concerns initial
kernels, not uniqueness of all larger-state dynamics. Finite-CTMC semigroup
theory and independent Kingman realization are cited background; the Lean
targets are the exact generator/coefficient/kernel statements.

The original fixed-count-rate extension has a simpler first-order obstruction.
The broader result allows altered holding rates and still classifies admissible
initial kernels.

## Remaining

Useful fixed-sample similarity models, time-dependent rates, hidden lineage
types, and efficient multispecies probability calculations under them remain
to be developed or assessed. The source question should remain partial.

degnan2005.4 was a fallback but was not developed once this exact route closed.
Generic importance-sampling observations were not packaged as a new solution.

## Validation

Exact finite checks and static synchronization passed. Lean was deliberately
not compiled. The PDF was built from its TeX source. No Palomar submission
or independent human review has occurred.
