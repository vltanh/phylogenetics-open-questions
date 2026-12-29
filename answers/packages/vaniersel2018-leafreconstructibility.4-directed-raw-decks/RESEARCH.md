# What raw leaf cards reveal

## Failure with a multiple-parent leaf

Prescribe indegree `1 + d[i]` at each taxon `i`, with at least one positive excess `d[i]`. The root is adjacent to the words of a fixed parity. Each word has a child representing its bit at each coordinate. The zero-bit vertex at coordinate `i` points to leaf `i`. The extra parents of the leaves have incoming arcs from pairs of bit vertices. This arrangement gives the unused bit vertices children and keeps their incidences with those extra parents symmetric.

Deleting a taxon frees its bit. Toggle that coordinate in every word and swap its bit vertices. This is an isomorphism to the opposite parity on the retained graph. No vertex needs to be suppressed. In the full graph the all-zero word has a path of length two to every taxon. No odd word has that property.

The [construction](lean/RawDeck/Parity.lean) supplies internally disjoint paths from the root to each pair of distinct taxa. If at least two coordinates have positive excess, omitting incidences between bit vertices and extra parents of the same coordinate rules out shortcuts.

## Reconstruction with one parent per leaf

At a lowest internal vertex, the only children are leaves. A single child exposes an unlabelled sink in its card. Otherwise there are siblings. A false sibling pair can arise in at most one card. Two witnesses therefore certify a true pair and their parent degrees reveal whether deleting a sibling suppresses its parent.

The [decoder](checks/raw_decks.py) checks for exposed sinks across the deck. In their absence it samples any four cards, comparing ordered pairs of parent names in each pair of sampled cards. A true sibling pair survives in at least two of them. The card used for the inverse may lie outside the sample. For densely indexed input, counting sorts implement these comparisons in linear time in the deck size. The Python implementation uses hash tables.

The [paper](docs/paper.pdf) treats reconstruction from a promised deck. It leaves recognition of inconsistent inputs, optimal certificate sizes and small positive cases outside its scope.
