# Lean formalization

The model uses finite rooted DAGs with each sink carrying one label from the common finite label set. Isomorphisms respect root, leaf labels, and arcs. Arc-head clusters enter the support once and enter the multiset with their arc multiplicities.

| Manuscript result | Lean declaration |
| --- | --- |
| Theorem 1, least integer metric majorant and preservation of positive distances | BipartitionLift.least_integer_metric_majorant |
| Theorem 1, equality on classes separated by the arc-cluster support | BipartitionLift.distance_agrees_on_separating_class |
| Theorem 2, exact bound for gluing fibre metrics | BipartitionLift.lift_metric_iff_fibre_bounds |
| The example following Theorem 2, capped arc-cluster multiplicities | BipartitionLift.multiplicity_lift_metric |
| Theorem 3, order of equally profiled visible vertices | BipartitionLift.visible_order_preserved |
| Theorem 3, restriction to anchored isomorphism candidates | BipartitionLift.isomorphism_iff_anchored_candidate |

The fibre theorem uses a general map to a metric space. A realized base point is supplied by the image of a third element. The alignment theorem takes valid topological orders as inputs. The manuscript establishes the count of invisible permutations and the executable time and space bounds. Published separation on reduced trees and tree-child networks with incomparable hybrid parents, and published Graph Isomorphism completeness, are source results.

From the package root, run the Python evidence and verify the source archive:

    python checks/verify.py
    python checks/independent.py
    python checks/sync_palomar.py
    python checks/package.py --check
    sha256sum -c SHA256SUMS

From the Lean directory, build the project and audit the Solution:

    lake build
    lake env lean scripts/Audit.lean

The [Comparator configuration](../lean/palomar/BipartitionLift/comparator.json) checks statement agreement and audits Solution dependencies. It enables Lean, NanoDa, and verified Con-Ron. The permitted axioms are propext, Quot.sound, and Classical.choice.
