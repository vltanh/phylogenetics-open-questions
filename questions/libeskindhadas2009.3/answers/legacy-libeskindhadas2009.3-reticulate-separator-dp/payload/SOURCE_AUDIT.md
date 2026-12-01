# Source, model, novelty and selection audit

## Question and repository screening

The exact catalogue row `libeskindhadas2009.3` asks for heuristics when both
host and parasite histories are reticulate, because the dynamic program used
by the original host-order metaheuristic assumes a parasite tree. Section 5,
p. 115, is the stated source. An exact-ID GitHub PR search for
`repo:vltanh/phylogenetics-open-questions "libeskindhadas2009.3"`, all states,
returned no matches on 2026-11-30 UTC. The question was unclaimed in the inspected
main catalogue at commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

Question `.2` has a different already-prepared fixed-time hardness package.
This package does not reproduce that reduction. It supplies the missing
per-host-timing primitive requested by `.3`.

## Primary sources inspected

1. R. Libeskind-Hadas and M. A. Charleston, *On the Computational Complexity of
   the Reticulate Cophylogeny Reconstruction Problem*, JCB 16(1), 105-117 (2009).
   DOI: https://doi.org/10.1089/cmb.2008.0084
   Full article reproduction, including journal pages and institutional cover:
   https://www.academia.edu/120531940/On_the_Computational_Complexity_of_the_Reticulate_Cophylogeny_Reconstruction_Problem
   Sections 3, 3.1 and 5 were inspected. The previously attempted institutional
   PDF returned HTTP 403; no access-control bypass was attempted.
2. R. Dechter, *Bucket elimination: A unifying framework for reasoning*,
   Artificial Intelligence 113(1-2), 41-85 (1999).
   DOI: https://doi.org/10.1016/S0004-3702(99)00059-4
   Author PDF: https://ics.uci.edu/~dechter/publications/r76A.pdf
   This is the prior framework used here, including induced-width analysis and
   conditioning. Generic variable elimination is not a novelty claim.
3. C. Conow, D. Fielder, Y. Ovadia and R. Libeskind-Hadas, *Jane: a new tool for
   the cophylogeny reconstruction problem*, Algorithms for Molecular Biology
   5, 16 (2010). https://doi.org/10.1186/1748-7188-5-16
   Full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC2830923/
   Its exact per-timing algorithm and outer genetic search concern trees.
4. Harvey Mudd technical report CS-2011-1, author PDF:
   https://www.cs.hmc.edu/~hadas/jane/TechReportCS-2011-1.pdf
   Its abstract describes edge-based dynamic programming for parasite trees.
5. *An improved node mapping algorithm for the cophylogeny reconstruction
   problem* (2014), DOI https://doi.org/10.1080/23256214.2014.906070.
   The publisher abstract was inspected in search results. Full-text access
   returned HTTP 403. The abstract discusses possible future improvements
   for generalized network cases; its full text was not reviewed.

Searches included the original title and combinations of reticulate
cophylogeny, parasite network, treewidth, variable elimination, exact algorithm,
and fixed times, with later sources included. No earlier implementation and
proof of this exact concrete compiler plus parasite-reticulation scope bound
was identified. This bounded search is not a certification of novelty.

## Exact model choices

Host dates are fixed for one invocation. A parasite state is one host arc and
one integer date inside both its window and that arc's lifetime. The lifetime
is open at the source and closed at the target. Parasite arc times increase
strictly. Tips use the prescribed host tip at that tip's date. Several
parasite tips may map to the same host tip.

At an endpoint, the child lineages admit paths with distinct first host arcs.
Only first arcs must be distinct; paths may meet farther down a reticulate
host. At an interior event, at least one child stays in the original host
lineage or a descendant. Other children must admit a contemporaneous landing
edge. A one-child event cannot switch its only child.

The source's four-cost vector is charged per outgoing parasite arc, with the
stated extra unused-host-branch losses at an endpoint. The local scores use
the independently shortest host distances written in Section 3.1. The
separate fork-admissibility condition does not require its witnessing paths
to realize these independent minima. The solver retains and labels both
certificates. A joint route-length objective would be a different local
score; this package does not assert that the two objectives coincide.

For one-child parasite hybridization events, `degree` permits degree-compatible
host endpoints, following the general degree rule in Section 3. The optional
`divergence` filter follows the wording of the tree-only endpoint branch in
Section 3.1. The exact algorithm works with either filter, and both agree on
the tree case. This distinction is exposed in input and paper, not hidden.

Nonnegative integer costs are formalized. Rational costs can be scaled.
Arbitrary negative costs, continuous time, path-disjoint routing, probabilistic
inheritance, and additional biological constraints at parasite hybridization
events are outside the claimed model.

## Throughput: earlier routes parked

The agent first audited the older nonbinary hybridization rows assigned in
this continuation. These routes did not produce a new theorem and are not
being repackaged as solutions:

- The broad 2007 multiple-tree extension is substantially covered by the
  arbitrary-many binary-tree FPT/kernel results of van Iersel and Linz (2013).
  Primary preprint: https://arxiv.org/abs/1207.7034
- General nonbinary kernels already have bounds depending on the number of
  trees or maximum degree; the old arbitrary-count, arbitrary-degree FPT
  question in the hybridization number alone remained a major unresolved
  gap in the later sources checked. No new proof was established.
  Primary preprint: https://arxiv.org/abs/1311.4045
- Li's 2014 recurrence-improvement route was blocked by the tagged,
  canonical-exit-node arguments used by the acyclic-forest algorithm. A
  smaller branching recurrence for untagged agreement forests does not by
  itself preserve that proof. The existing 4.83 constant already rounds
  `2(1+sqrt(2))`; changing its decimal is not a new result.
  Primary thesis:
  https://dalspaceb.library.dal.ca/server/api/core/bitstreams/fe7f80da-348a-4971-8193-d08e4fba8475/content
- A missing-taxa/shared-gall observation was recorded as a possible direction,
  but neither novelty nor a substantial algorithmic consequence was established.

The pivot was to the untouched 2009 cophylogeny heuristic question because its
shared-vertex obstruction admits an explicit exact state-space treatment and
an executable result. No settled old theorem is claimed as new work here.

## Remaining research work

1. Specialist review of the source scoring convention and endpoint extension.
2. Kernel compilation, independent comparator and NanoDa execution.
3. Benchmarks on biological network pairs and a controlled comparison of
   host-order search strategies; the current checks establish correctness on
   small exact instances, not real-data performance.
4. Better order selection, sparse factors, and memory reduction. The present
   bound is exponential in parasite reticulation count; no polynomial-time
   algorithm for unrestricted reticulate parasites is claimed.
