# Card ambiguities

On a simple asymmetric cubic generator the order of entries on an oriented edge is recoverable from the decorated network. Interchanging consecutive entries changes that order but leaves both corresponding cards equivalent. A surviving entry between the deleted ones separates their positions in the common core.

The [exhaustive checker](../checks/verify.py) uses the Frucht graph. For distinct missing positions it tries every subdivision and every direct attachment allowed by the remaining card. For coincident positions there can be a cherry, either order along the edge, or a degree-four attachment. It tests these possibilities up to label-preserving isomorphism. A triangle exercises multiplicity two in the suppressed card.

The [pairing estimates](../progress/quantitative-defect-bridge.md) quantify the effect of coincident parents and of defects hidden by marked edges in the configuration model.
