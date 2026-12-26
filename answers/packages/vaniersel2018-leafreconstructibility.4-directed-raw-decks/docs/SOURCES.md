# Source and selection audit

Question: `vaniersel2018-leafreconstructibility.4`, from van Iersel and Moulton,
*Leaf-Reconstructibility of Phylogenetic Networks*, SIAM J. Discrete Math. 32
(2018), 2047-2066, DOI https://doi.org/10.1137/17M1111930.

## Exact conventions

The final published PDF is available at
https://pure.tudelft.nl/ws/portalfiles/portal/53686867/17M1111930.pdf.
Section 3 defines the unrooted raw deck by deleting a vertex and suppressing
degree-two vertices. Section 8 introduces a different, more aggressively
cleaned phylogenetic deck. Section 10, page 2065, asks about directed networks,
described as DAGs with one root and labelled leaves, without specifying all
details of a directed deletion operation. It cites Huber et al. as motivating
examples, while retaining directed leaf reconstructibility as an open issue.

Huber, van Iersel, Moulton and Wu, *How Much Information Is Needed to Infer
Reticulate Evolutionary Histories?*, Systematic Biology 64 (2015), 102-111,
published online in 2014, DOI https://doi.org/10.1093/sysbio/syu076, proves
counterexamples for **pruned induced subnets** on every proper leaf subset.
Its restriction starts at the lowest stable ancestor, discards vertices
outside retained root-to-leaf paths, and suppresses degeneracies and parallel
arcs. A full author manuscript was inspected at
https://ueaeprints.uea.ac.uk/id/eprint/50279/2/submitted_main.pdf.

Erdos, van Iersel and Jones, *Not all phylogenetic networks are
leaf-reconstructible*, J. Math. Biol. 79 (2019), 1623-1638,
DOI https://doi.org/10.1007/s00285-019-01405-9, Section 2.1 explicitly explains
that rooted subnet restriction can remove many vertices, so those rooted
counterexamples cannot simply be unrooted to obtain raw-deck counterexamples.
Full text inspected at https://link.springer.com/article/10.1007/s00285-019-01405-9.

Accordingly the present claim explicitly retains unary roots, unlabelled
sinks and parallel arcs and suppresses only directed (1,1) vertices. It assumes
each labelled sink has indegree one. It does not contradict the published
pruned-subnet counterexamples or claim that the two operations are equivalent.

## Search scope

Searches on 2026-11-29 included the exact paper titles and combinations of
`directed`, `rooted`, `leaf-reconstructibility`, `leaf-reconstructible`, and
`cherry`. Primary papers were preferred to surveys and secondary summaries.
No published version of the present raw directed three-card argument was
located. This is a bounded literature audit, not a proof of research priority.

The repository audit inspected main at
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, all 35 category rows, the complete
main file tree, 307 visible branches and 285 open/closed pull requests, plus
targeted commit searches and generic combinatorics, network and identifiability
research ledgers. No earlier approach to this exact directed raw-deck question
was found. Existing unrooted tree-deck projects concern different observations.

## Integration review, December 1, 2026

The original published 2018 PDF was checked directly at Section 10, p.2065,
including its reference to the directed counterexamples. Its SHA-256 is
`bd2f0af725d5ba551639d60cd338c67a0ce9f1f9f1b665dd0a7c6bc29253c219`. The directed question is not supplied with a complete
deck operation there; the raw theorem is therefore retained as **Partial**,
with the original PR open. The theorem's positive raw result and the
2015 negative pruned-subnet result have different observations.

The author manuscript of [Huber et al.](https://ueaeprints.uea.ac.uk/id/eprint/50279/2/submitted_main.pdf)
was rechecked at the subnet definition (manuscript pp.8–9), and the published
[Erdős et al. Section 2.1](https://doi.org/10.1007/s00285-019-01405-9)
explicitly separates local deletion from more extensive pruning. Fresh
searches combining directed/rooted/raw/leaf-reconstructibility/three-card
returned no published exact raw theorem. The question-package provenance
map associates this identifier only with #379; the imported packages for
.7 and .9 concern other questions. The source archive and canonical repair
are copies of one contribution, not separate answers.
