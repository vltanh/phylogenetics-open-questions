# Research log and remaining work

## Selection

Targeted Wilkinson 2007 Table 2 because it asks explicit long-standing structural questions, and five unknown cells can be settled by a single unique-optimum witness. Previously attempted MSS and triplet-consensus questions were excluded. Average-dendrogram and MinCut routes were considered but parked: reproducing already known structural properties or silently substituting UPGMA for the original KITCH least-squares method would not answer the intended question.

## Discovery and strengthening

A seeded exact binary-tree search (seed 541) found three sources unanimously displaying `01|2` with a unique contradictory Purvis optimum. The final proof does not depend on the search procedure. Extending from the 945 binary candidates to every one of the 2,752 rooted topologies eliminated any concern that a multifurcating optimum would change strict consensus.

The optimum also has a component absent from every source, so the same profile settles all five unknown cells rather than only triplet sub-Pareto. The exact weight analysis initially produced four necessary facet inequalities; exact rational certificates showed them sufficient. Inspection of zero-weight boundaries then identified a fifth rival of difference `(2,0,0)`. The stronger certificate support condition completed uniqueness on the entire nonnegative orthant.

## Established

- All five unknown entries for Purvis MRP* are negative.
- Unique topology with a strict score gap over every rooted candidate.
- Exact nonnegative optimum cone and exact uniqueness condition, including coordinate boundaries.
- The contradictory outcome persists throughout the unique-optimum region.

## Remains open / not claimed

- Other unknown cells for other methods in `wilkinson2007.1`; the catalogue question remains partial.
- Minimality of six taxa or three distinct source trees.
- Global characterization of profiles for which Purvis MRP* satisfies these properties.
- An arbitrary-taxon extension by leaf cloning. No such unproved padding claim is used.
- Which weights outside this topology's optimum cone still yield a different violating optimum; the cone theorem is about this topology, not a complete classification of every possible failure.
- Lean compilation and comparator execution, deliberately omitted in this pass. Source review and exact independent checks are recorded separately.

Throughput decision: stop extending this settled package after the full coordinate-boundary result; move the available reviewer to another question rather than pursuing minimality or an unproved general padding theorem.
