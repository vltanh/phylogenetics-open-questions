# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/UltrametricGaussian/comparator.json`

Lean verifies the geometric and finite-measure transfer steps, profile identities and confidence envelope. For sequence data it checks the null reduction, count-gap comparison, mixture algebra and discrete tail bound. Gaussian isoperimetry, the multinomial sampling law, asymptotic calibration and consistency are paper or cited inputs.
