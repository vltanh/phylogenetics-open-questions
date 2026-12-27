# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The [comparison settings](lean/palomar/EndpointAnchoring/comparator.json) name the Challenge and Solution modules. Run `lake build` from `lean/` and `python3 checks/verify.py` from the package root.

The endpoint checker compares exact enumeration against the maximum weight chain for each pair of endpoint anchors. The solver tests include signed weights, rational thresholds and orientation. The reduction preserves the packing problem under the specified preprocessing assumptions.
