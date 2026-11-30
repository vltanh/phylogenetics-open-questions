# Selection and source audit

Question: `hellmuth2019.4`, HGT extension of event-labelled TreeNet reconciliation.
Status: **Partial**.

The repository/PR inventory excluded the existing `hellmuth2019.1` fixed-host polynomial reconciliation draft and `hellmuth2019.3` hybrid-vertex folding-gap draft. The present construction is not an optimization of either: it adds transfer-labelled gene edges, incomparable transfer positions and explicit contemporary landing arcs.

## Primary sources inspected

1. Hellmuth, Huber and Moulton (2019), [author manuscript](https://ueaeprints.uea.ac.uk/id/eprint/71822/1/paper.pdf), [DOI](https://doi.org/10.1007/s00285-019-01414-8). Definition 1 permits parallel arcs; Definition 2 gives the TreeNet conditions; the last Outlook paragraph asks for transfer events. The `Q_N²` relation requires different successor vertices and permits selecting a child image twice. It does not merely count two parallel outgoing arcs.
2. Hellmuth (2017), [publisher text](https://link.springer.com/article/10.1186/s13015-017-0114-z). Uses the transfer-deleted forest and observability O1--O3. Its triple characterization concerns a species tree, not the arbitrary network constructed here.
3. Nøjgaard et al. (2018), [publisher text](https://link.springer.com/article/10.1186/s13015-018-0121-8). Supplies the established event/date framework and distinguishes the transfer time from the next event in the recipient lineage.
4. Lafond and Hellmuth (2020), [publisher text](https://link.springer.com/article/10.1186/s13015-020-00175-0). Gives cubic-time construction of an unknown time-consistent species tree when one exists. It is credited, not claimed as new.

Searches for event-labelled network/HGT reconciliation, TreeNet/HGT, and folding with transfer found these primary works and nearby forest-based/perfect-transfer-network work. The latter has different input objects and semantics. This is a targeted prior-art review, not an exhaustive novelty certificate.

## Reasoning checkpoint

Deleting transfer edges alone creates unary internal vertices, which violate the species-network degree rules. Suppression can interfere with incoming-arc images and transfer incomparability. Ghost completion solves that concrete obstruction: replace each removed outgoing transfer edge by a species label already in the donor's vertical support. Every original internal outdegree is then retained.

Folding only terminal occurrences does not create paths between distinct component interiors. Ghost labels preserve exactly the existing vertical species support, so a transferred gene leaf cannot become reachable from its donor under O3b. These two statements handle internal and leaf recipients separately. O3a supplies genuinely different successor vertices for every speciation, including cases with some parallel terminal arcs.

All internal event dates fit in half-unit intervals between strictly increasing integer depths. Each recipient's component stem starts at the crown, so it crosses its donor's event date. This proves a concrete simultaneous landing condition, not just an abstract endpoint order.

## Limits

Parallel arcs and unnecessary reticulations are possible, even for the smallest example. Only the general directed-multigraph host model is covered. Simple/binary/temporal-class networks, minimum networks, likelihood, inference and identification are not claimed. The use of strict dates on all arcs is explicit and must not be confused with the equal-hybrid-parent definition of temporal networks.

## Verification boundary

The finite parent-map input, full target graph, degree and reachability rules, reconciliation, dates and count bounds are all present in the Lean statements/proof drafts. No graph or reconciliation conclusion is assumed in the input. Tree depth can be any strictly increasing nonnegative integer rank; ordinary depth is one choice. Heights are ordinary finite-tree heights, used only to select a vertical leaf. The authoring agent and root independently reviewed the mathematical construction. Source-level corrections include transport direction, explicit finite-cardinality function arguments, classical decidability scope and exact HGT input assumptions.

The proof scripts remain **uncompiled**. There is no kernel, executed-axiom, Comparator or NanoDa result. The submission package preserves these limits.
