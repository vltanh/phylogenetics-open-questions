# Certifying unrooted subtree-transfer distances with discordant quartets

This package gives a partial answer to `hein1996.1` for unrooted binary trees with unit move costs. Disjoint discordant quartet spans give a lower bound for both TBR and literal unrooted SPR. The complement of a maximum agreement subtree gives the exact number of single-leaf SPR moves needed. The tool returns a witnessed factor-two bound whenever the upper bound is at most twice the lower bound, and certifies both distances when the bounds agree.

- [Draft manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Source audit](docs/sources.md) and [credits](docs/CREDITS.md).
- [Certificate tool](scripts/quartet_certificates.py) and [exhaustive checker](checks/verify.py).
- [Draft Lean targets](lean/QuartetCertificates/Core.lean) and [standalone Palomar archive](palomar-source.zip).

## Run the six-leaf example

Use Python 3.10 or later. Save this JSON as `trees.json`. The input gives the undirected edges of two binary unrooted trees with the same leaf labels. Every vertex of degree one is identified by its taxon label. Internal names are local identifiers.

```json
{
  "left": [
    ["a","i3"], ["b","i0"], ["c","i0"], ["d","i1"], ["e","i2"], ["f","i3"],
    ["i0","i1"], ["i1","i2"], ["i2","i3"]
  ],
  "right": [
    ["a","i2"], ["b","i1"], ["c","i0"], ["d","i1"], ["e","i3"], ["f","i3"],
    ["i0","i1"], ["i0","i2"], ["i2","i3"]
  ]
}
```

```sh
python scripts/quartet_certificates.py trees.json
python checks/verify.py
```

The answer includes independently verifiable quartet packs, an agreement set, and a sequence of leaf moves. A move prunes the named leaf, suppresses its former parent, and attaches the leaf by subdividing the indicated edge in that order. The example has lower bound 1 and upper bound 2. The manuscript distinguishes its exact TBR distance of 1 from its exact unrooted SPR distance of 2.

The checker compared 5,692 tree pairs through six taxa. It also checks disjoint local conflicts with matching bounds and an infinite family in which the bounds diverge. The implementation directly enumerates quartets and takes polynomial time. The result certifies a particular class, and a universal below-three bound for unrooted TBR remains outside its scope.

## Lean and Palomar

Seven proofs remain unfinished. Lean and Mathlib are pinned. The standalone archive includes both draft modules, Comparator configuration, manuscript, checker and a SHA-256 manifest. Lean compilation and Comparator were deferred.
