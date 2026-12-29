# Sharp correction bounds for selected rooted subnetworks

A merger revises disagreeing subnetwork records by maximizing retained weight subject to event evidence and breaking ties by a supplied topology score. Uniform correction is equivalent to survival of the evidence and absence of a split of any same-guide difference set into parts of cost at most the error budget. With unit costs and mutable witnesses, uniform recovery from t errors and e erasures holds exactly when each event has more than t + e witnesses and each distinct same-guide pair differs on more than 2t + e records.

The draft gives an exact revision rule for the maximum-compatible-subset objective. It takes the event interpretation, admissible candidates and attained scores as inputs. Lean verifies optimality, sharp robustness criteria, local voting and their gall specialization in the arm model. The graph interpretation, external trinet reconstruction theorems, enumeration and continuous likelihood optimization are outside the kernel proof.

[Paper](../../../answers/packages/dimple.4-sharp-subnetwork-repair/docs/paper.pdf) · [Proof map](../../../answers/packages/dimple.4-sharp-subnetwork-repair/docs/FORMALIZATION.md)
