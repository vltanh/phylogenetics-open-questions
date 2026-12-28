# Literature and prior-work audit

Audit date: 2026-11-29 (America/Chicago).

## Catalogue question

`vaniersel2018-leafreconstructibility.9` asks whether an analogue of Kelly's
lemma exists for leaf reconstructibility. The source is Leo van Iersel and
Vincent Moulton, *Leaf-Reconstructibility of Phylogenetic Networks*, SIAM
Journal on Discrete Mathematics 32 (2018), DOI
[10.1137/17M1111930](https://doi.org/10.1137/17M1111930).
[Author manuscript](https://ueaeprints.uea.ac.uk/id/eprint/67326/1/leaf_reconstructible_SIDMA.pdf).
The question is Remark 2 on manuscript page 7; the published location in the
catalogue is Section 4, page 2052.

The source's cards delete a leaf and suppress the resulting degree-two
vertex. Cards are pseudonetworks: parallel edges must be kept. Its remark
asks for some suitable analogue; it does not specify an occurrence convention
under which an identity has already been conjectured. The present package
specifies that convention explicitly and proves a theorem for it.

## Relevant subsequent result

P. L. Erdős, L. van Iersel, and M. Jones, *Not all phylogenetic networks are
leaf-reconstructible*, Journal of Mathematical Biology 79 (2019), 1623–1638,
DOI [10.1007/s00285-019-01405-9](https://doi.org/10.1007/s00285-019-01405-9).
[Open-access article](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800874/).

This disproves general leaf reconstructibility, including the binary case.
That negative result is consistent with the present identity: the identity
has coefficient zero for supports using every leaf, and so gives no count
recovery in that grade. No claim of reconstructing all networks is made here.

## Search record

Primary-source searches included the exact phrases:

- `"Kelly" "leaf-reconstructibility"`
- `"Kelly" "phylogenetic networks"`
- `"phylogenetic" "Kelly’s lemma"`
- `"leaf deck" "topological" count`
- `"leaf" "reconstruction" "homeomorphic" subgraphs`

The searches recovered the original remark and related reconstruction
literature, but no earlier theorem with the same leaf-supported, indexed
topological-subgraph occurrence convention. Standard graph Kelly identities
use vertex-deleted cards and ordinary subgraph occurrences, so they cannot
be substituted unchanged when degree-two suppression alters path lengths.

## Repository exclusion search

The repository audit checked main, open and closed pull requests, and the
recent research branch history. Previously attempted induced-subtree and
deck questions were excluded, including the leaf-induced growth project,
universal-tree projects, tree-deck reconstruction, five-leaf inducibility,
and the even-tree finite-extremality attempt in `COMBINATORICS_ROUND2.md`.
No prior attempt at question `.9` was identified in that audit.

This directory treats only `.9`. It does not reopen the excluded questions
or claim the 2019 negative reconstruction result as new.
