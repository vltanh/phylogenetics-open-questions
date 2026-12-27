# Sparse refinement of placement trees

Given the correct unrooted binary backbone topology and alignment, a centroid search infers the placement edge for each fragment. A sweep of observed ancestor depths constructs a unique positive-length binary topology or distinct compatible witnesses. For $b$ backbone leaves, $f$ fragments and $m$ supplied overlaps, it uses $O((b+f+m)\log(2+b+f+m))$ unit-cost operations and linear storage. Under stationary JC69, alternatives have the same law on every supplied mask. A separation bound allows estimated distances.

Exact additive distances suffice to locate fragments and recover each identifiable group on a binary backbone. The accuracy bound uses correctly aligned sites, shared JC69 branch lengths and separation. The method permits missing overlaps and estimates placement edges. Its operation count excludes discovering overlaps and computing distances from sequences.

[Paper](../../../answers/packages/smirnov2021.3-anchored-fragments/docs/paper.pdf) · [Proof map](../../../answers/packages/smirnov2021.3-anchored-fragments/docs/REPORT.md)
