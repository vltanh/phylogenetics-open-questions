# Competing hierarchies

For proper equidistant rooted trees, normalize each observed subtree length by the size of its leaf set. A constant linear combination of the cluster columns can remove positive target coordinates and introduce negative coordinates when the resulting support is laminar. Corralling excludes every such removal. Topological lassoing excludes every nonzero allowed direction. Exact rational tests apply to mixed orders as well as fixed k. A gain graph gives a faster fixed-tree test for triples.

The normalized cut sum is root height minus a linear cluster term. Any equal observations give a direction with positive coordinates confined to target clusters. Keeping the nonpositive target coordinates and adjoining the negative support gives a subhierarchy of the competitor. Conversely a direction of this form gives positive lengths on the designated supports and raising both roots makes all pendants positive. Applying the corral condition in both signs forces weight uniqueness. Rational elimination gives polynomial-size witnesses of failure.

The [proof](all_orders_rank_addendum.pdf) gives signed directions, the rational certificate bound and an exact decision procedure. The [implementation](../checks/all_orders_rank_check.py) enumerates competing hierarchies.
