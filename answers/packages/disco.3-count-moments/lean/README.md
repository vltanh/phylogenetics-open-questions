# DiscoCount Palomar draft

Lake pins Lean v4.37.0-rc1 and Mathlib at
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The archive contains the whole
source project and the lockfile. The Palomar files are in
`palomar/DiscoCount`.

The Challenge and Solution each have five matching unfinished proof bodies.

1. Derive the observable moment ratio from the split and observation
   conditional products and the all-zero observation event.
2. Derive the strictly increasing second moment from the conditional mean
   and the positive conditional variance increment.
3. Prove positivity of the unfiltered internal edge length from its wing
   survival probabilities.
4. Verify the three exact quartet sums from the four-species filter.
5. Verify the six-taxon BME difference and its strict sign.

The conditional expectation interface encodes the mean and product laws of
the paper and assumes the split product law obtained there from conditional
independence. The finite tree and linear branching process construction, the
full unfiltered survival-to-wing representation, the estimator limits and
continuity argument remain to be formalized. The declarations are draft
targets. Lean elaboration, kernel verification and Comparator were deferred.
